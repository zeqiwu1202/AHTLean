import AHT.Geometry.Relative
import AHT.Geometry.Selection

/-! The feasible coefficient and its quadratic form in population
coordinates. -/
noncomputable section
open ContinuousLinearMap Real
namespace AHT.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem rotated_gram (Q : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] F) :
    (T.comp (rot Q)).comp (adjoint (T.comp (rot Q))) = T.comp (adjoint T) := by
  rw [adjoint_comp,adjoint_rot]
  apply ContinuousLinearMap.ext
  intro x
  change T (Q (Q.symm (adjoint T x))) = _
  rw [Q.apply_symm_apply]; rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem coefficient_error (U : E →ₗᵢ[ℝ] F) (R : F →L[ℝ] F) (V : E →ₗᵢ[ℝ] F)
    (Q : E ≃ₗᵢ[ℝ] E) :
    ‖R.comp ((synth V).comp (rot Q)) - synth U‖ ≤
      ‖R-1‖ + ‖(synth V).comp (rot Q) - synth U‖ := by
  let A := (synth V).comp (rot Q)
  have hA : ‖A‖ ≤ 1 := synth_bound (V.comp Q.toLinearIsometry)
  have hu : R.comp A - synth U = (R-1).comp A + (A-synth U) := by
    apply ContinuousLinearMap.ext; intro x
    simp only [sub_apply, add_apply, comp_apply, one_apply]
    abel
  rw [hu]
  exact (norm_add_le _ _).trans (add_le_add_left (((R-1).opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hA)) _)

variable [Nontrivial E]

theorem feasible_coefficient {A Ah : E →ₗᵢ[ℝ] F} {M N : F →L[ℝ] F} {δ : ℝ}
    (f : Relative M N δ) (h : ‖projector (pull f.U Ah) - projector A‖ < 1) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ‖(N.comp (synth Ah)).comp (rot Q) - synth A‖ +
      ‖(N.comp (synth Ah)).comp (adjoint (N.comp (synth Ah))) - projector A‖ ≤
      8*δ + 8 * ‖projector (pull f.U Ah) - projector A‖ := by
  let V := pull f.U Ah
  obtain ⟨Q,_,_,hq⟩ := align A V h
  let T := (N.comp (synth Ah)).comp (rot Q)
  have ht : T = f.R.comp ((synth V).comp (rot Q)) := by
    apply ContinuousLinearMap.ext
    intro x
    change N (Ah (Q x)) = f.R (f.U.symm (Ah (Q x)))
    rw [← f.back, f.U.apply_symm_apply]
  have hu : ‖T‖ ≤ 2 := by
    rw [ht]
    exact (f.R.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (synth_bound (V.comp Q.toLinearIsometry))).trans f.bound)
  have hh : ‖T - synth A‖ ≤ 2*δ + 2 * ‖projector V - projector A‖ := by
    rw [ht]
    exact (coefficient_error A _ V Q).trans (add_le_add f.inverse
      (hq.trans (mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (norm_nonneg _))))
  have hg := gram_error T (synth A)
  have hg' := hg.trans (mul_le_mul_of_nonneg_right
    (show ‖T‖ + ‖synth A‖ ≤ 3 by linarith [synth_bound A]) (norm_nonneg _))
  refine ⟨Q,?_⟩
  rw [← rotated_gram Q]
  change ‖T - synth A‖ + ‖T.comp (adjoint T) - (synth A).comp (adjoint (synth A))‖ ≤
    8*δ + 8 * ‖projector V - projector A‖
  linarith

end AHT.Spectral
