import AHT.Power.MeasurableMatrix

/-! Transformation of rectangular population and sample moments. -/
noncomputable section
open MeasureTheory ContinuousLinearMap InnerProductSpace
open AHT.Power.MatrixOps AHT.Spectral AHT.Covariance
namespace AHT.Raw
variable {Z E F R : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] {n : ℕ}

section
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] (X : Z → E) (Y : Z → F) (U : E →L[ℝ] R) (V : F →L[ℝ] T)

def transform := (compL ℝ R F T V).comp ((compL ℝ R E F).flip (adjoint U))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ T] in
theorem transform_apply (M : E →L[ℝ] F) :
    transform U V M = V.comp (M.comp (adjoint U)) := rfl

omit [MeasurableSpace Z] [FiniteDimensional ℝ F] [FiniteDimensional ℝ T] in
theorem observation_transform (z : Z) :
    observation (U ∘ X) (V ∘ Y) z = transform U V (observation X Y z) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [observation, transform_apply, comp_apply, Function.comp_apply,
    rankOne_apply, adjoint_inner_right, map_smul]

omit [MeasurableSpace Z] [FiniteDimensional ℝ F] [FiniteDimensional ℝ T] in
theorem empirical_transform (z : Fin n → Z) :
    empirical (U ∘ X) (V ∘ Y) z = V.comp ((empirical X Y z).comp (adjoint U)) := by
  simp only [← transform_apply, empirical, observation_transform, map_smul, map_sum]

theorem cross_transform (h : Integrable (observation X Y) μ) :
    cross μ (U ∘ X) (V ∘ Y) = V.comp ((cross μ X Y).comp (adjoint U)) := by
  simp only [cross, observation_transform, ← transform_apply]
  exact (transform U V).integral_comp_comm h
end

omit [MeasurableSpace Z] [FiniteDimensional ℝ E] in
theorem empirical_pos (X : Z → E) (z : Fin n → Z) : (empirical X X z).IsPositive := by
  exact (isPositive_sum _ fun _ _ => isPositive_rankOne_self _).smul_of_nonneg (by positivity)

theorem adjoint_inv {P : E →L[ℝ] E} (h : P.IsPositive) :
    adjoint (Ring.inverse P) = Ring.inverse P := by
  change star (Ring.inverse P) = _
  rw [← Ring.inverse_star,h.isSelfAdjoint.star_eq]

end AHT.Raw
