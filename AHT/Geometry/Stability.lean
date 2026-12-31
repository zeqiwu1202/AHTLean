import AHT.Geometry.Augmented

/-! Stability of the augmented instrument projector in operator norm. -/
noncomputable section
open ContinuousLinearMap Real
namespace AHT.Spectral
variable {E F G R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ G] [InnerProductSpace ℝ R]

theorem product_error (A B : F →L[ℝ] G) (U V : E →L[ℝ] F) :
    ‖A.comp U - B.comp V‖ ≤ ‖A-B‖ * ‖U‖ + ‖B‖ * ‖U-V‖ := by
  have he : A.comp U - B.comp V = (A-B).comp U + B.comp (U-V) := by
    apply ContinuousLinearMap.ext
    intro x; simp only [comp_apply, add_apply, sub_apply, map_sub]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((A-B).opNorm_comp_le _) (B.opNorm_comp_le _))

theorem synth_bound (A : E →ₗᵢ[ℝ] F) : ‖synth A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact (A.norm_map x).le

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem proj_bound (A : E →ₗᵢ[ℝ] F) : ‖projector A‖ ≤ 1 := by
  refine ((synth A).opNorm_comp_le (analysisMap A)).trans ?_
  rw [analysisMap, adjoint.norm_map]
  exact mul_le_one₀ (synth_bound _) (norm_nonneg _) (synth_bound _)

theorem gram_error (A B : E →L[ℝ] F) :
    ‖A.comp (adjoint A) - B.comp (adjoint B)‖ ≤ (‖A‖ + ‖B‖) * ‖A-B‖ := by
  have h := product_error A B (adjoint A) (adjoint B)
  rw [← map_sub, adjoint.norm_map, adjoint.norm_map, mul_comm ‖A-B‖, ← add_mul] at h
  exact h

theorem proj_error (A B : E →ₗᵢ[ℝ] F) :
    ‖projector A - projector B‖ ≤ 2 * ‖synth A - synth B‖ := by
  exact (gram_error (synth A) (synth B)).trans (mul_le_mul_of_nonneg_right
    (by linarith [synth_bound A,synth_bound B]) (norm_nonneg _))

theorem guided_error (V V' : E →ₗᵢ[ℝ] F) (B B' : R →ₗᵢ[ℝ] F) :
    ‖guided V' B' - guided V B‖ ≤ ‖projector V' - projector V‖ + ‖synth B' - synth B‖ :=
  (product_error (projector V') (projector V) (synth B') (synth B)).trans
    (add_le_add (mul_le_of_le_one_right (norm_nonneg _) (synth_bound _))
      (mul_le_of_le_one_left (norm_nonneg _) (proj_bound _)))

variable [FiniteDimensional ℝ R] [Nontrivial R]
  {V V' A A' : E →ₗᵢ[ℝ] F} {B B' : R →ₗᵢ[ℝ] F} {c : ℝ}

/-- Projection onto the retained subspace, plus the guided projection,
minus the projection onto the guided image of the retained space. -/
theorem augmented_stability (ha : Augmented V B A) (ha' : Augmented V' B' A')
    (hc : 0 < c) (hl : c ≤ minStretch ((analysisMap V).comp (synth B)))
    (hs : ‖projector V' - projector V‖ + ‖synth B' - synth B‖ ≤ c/2) :
    ‖projector A' - projector A‖ ≤
      (1+2/c) * ‖projector V' - projector V‖ + (2+2/c) * ‖synth B' - synth B‖ := by
  rw [← guided_min] at hl
  have hu := guided_error V V' B B'
  have ht := minStretch_perturb (guided V B) (guided V' B')
  rw [norm_sub_rev] at ht
  have hv : c/2 ≤ minStretch (guided V' B') := by linarith
  have hi := injective_of_pos _ (hc.trans_le hl)
  have hi' := injective_of_pos _ ((half_pos hc).trans_le hv)
  obtain ⟨W,_,_,_,_,_,hw⟩ := polar hi
  obtain ⟨W',_,_,_,_,_,hw'⟩ := polar hi'
  have hgap := (row_space_perturbation hw hw' hi').2.2
  have hb : ‖projector W' - projector W‖ ≤
      (‖projector V' - projector V‖ + ‖synth B' - synth B‖) / (c/2) :=
    hgap.trans (div_le_div₀ (by positivity) hu (half_pos hc) hv)
  rw [ha'.projector_eq hw', ha.projector_eq hw]
  have he : projector B' + (projector V' - projector W') -
      (projector B + (projector V - projector W)) =
      (projector B' - projector B) + (projector V' - projector V) -
        (projector W' - projector W) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add_left (proj_error B' B) _)) hb).trans_eq (by
      field_simp; ring))

end AHT.Spectral
