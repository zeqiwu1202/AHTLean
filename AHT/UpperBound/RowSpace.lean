import AHT.UpperBound.Frames

/-! Row-space perturbation. The row dimension and the ambient
dimension are arbitrary. Both matrices use the same spaces. -/
open ContinuousLinearMap Real
noncomputable section
namespace AHT.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [CompleteSpace F]
    {U V : E →ₗᵢ[ℝ] F} {S T : E →L[ℝ] F}

theorem range_fixed (hs : Set.range S ⊆ Set.range U) (x : E) :
    projector U (S x) = S x := by
  obtain ⟨y,hy⟩ := hs (Set.mem_range_self x)
  rw [← hy, projector_synth]

theorem coordinates (ht : Set.range T = Set.range V) (hi : Function.Injective T) :
    Function.Bijective ((analysisMap V).comp T) := by
  constructor
  · intro x y he
    apply hi
    rw [← range_fixed ht.le x, ← range_fixed ht.le y]
    exact congrArg V he
  · intro x
    obtain ⟨y,hy⟩ := ht.ge (Set.mem_range_self x)
    exact ⟨y, by rw [comp_apply, hy, analysis_synth]⟩

variable [Nontrivial E]

omit [Nontrivial E] in
theorem coordinate_minStretch (ht : Set.range T = Set.range V) :
    minStretch ((analysisMap V).comp T) = minStretch T := by
  have he (x : E) : ‖(analysisMap V).comp T x‖ = ‖T x‖ :=
    (V.norm_map _).symm.trans (congrArg norm (range_fixed ht.le x))
  simp only [minStretch, he]

/-- The coordinate inverse exists and has exactly the reciprocal norm.
No lower bound on the original matrix S is needed. -/
theorem guided_residual_identity (hs : Set.range S ⊆ Set.range U)
    (ht : Set.range T = Set.range V) (hi : Function.Injective T) :
    ∃ R : E →L[ℝ] E, (analysisMap V).comp T ∘L R = ContinuousLinearMap.id ℝ E ∧
      R.comp ((analysisMap V).comp T) = ContinuousLinearMap.id ℝ E ∧
      gap U V = (residual U).comp ((T-S).comp R) ∧ ‖R‖ = 1 / minStretch T := by
  let A := (analysisMap V).comp T
  let e := LinearEquiv.ofBijective A.toLinearMap (coordinates ht hi)
  let R := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hr (x : E) : A (R x) = x := e.apply_symm_apply x
  have hl (x : E) : R (A x) = x := e.symm_apply_apply x
  refine ⟨R, ContinuousLinearMap.ext hr, ContinuousLinearMap.ext hl, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    have he : T (R x) = V x :=
      (range_fixed ht.le _).symm.trans (congrArg V (hr x))
    have hz : residual U (S (R x)) = 0 := sub_eq_zero.mpr (range_fixed hs _).symm
    rw [comp_apply, comp_apply, sub_apply, map_sub, hz, sub_zero, he]
    rfl
  · have hp := minStretch_pos T hi
    have hA : minStretch A = minStretch T := coordinate_minStretch ht
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      have h := minStretch_le A (R x)
      rw [hA, hr] at h
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' hp]
      exact h
    · obtain ⟨x,hx,he⟩ := minStretch_attained A
      rw [div_le_iff₀ hp, ← hA, he]
      have hu := R.le_opNorm (A x)
      rwa [hl, hx] at hu

theorem gap_perturbation (hs : Set.range S ⊆ Set.range U)
    (ht : Set.range T = Set.range V) (hi : Function.Injective T) :
    ‖gap U V‖ ≤ ‖T-S‖ / minStretch T := by
  obtain ⟨R,_,_,he,hr⟩ := guided_residual_identity hs ht hi
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) (minStretch_nonneg _))
  intro x
  rw [he, comp_apply, comp_apply, div_eq_mul_one_div, ← hr, mul_assoc]
  exact (residual_contraction _ _).trans (((T-S).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg _)))

/-- Lemma B.3. Here U and V synthesize the original and perturbed
orthonormal rows. S and T denote the transposed data matrices. -/
theorem row_space_perturbation (hs : Set.range S = Set.range U)
    (ht : Set.range T = Set.range V) (hi : Function.Injective T) :
    ‖projector V - projector U‖ = ‖gap U V‖ ∧
    ‖gap U V‖ = √(1 - minStretch (overlap V U)^2) ∧
    ‖projector V - projector U‖ ≤ ‖T - S‖ / minStretch T := by
  exact ⟨projector_difference U V, (gap_symm U V).symm.trans (gap_norm V U),
    (projector_difference U V).trans_le (gap_perturbation hs.le ht hi)⟩

end AHT.Spectral
