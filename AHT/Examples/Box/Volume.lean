import AHT.Examples.Spectrum

/-! Linear changes of variables for the weighted Fourier representation. -/
open MeasureTheory AHT.LowerBound Real
noncomputable section
namespace AHT.Examples.Box
open Bump FourierSpace Spectrum
variable {d : ℕ} {p : ℝ}

abbrev Aut (d : ℕ) := Euclidean d ≃L[ℝ] Euclidean d
variable (e : Aut d)

def jac := |(LinearMap.det (e.toLinearEquiv : Euclidean d →ₗ[ℝ] Euclidean d))⁻¹|
theorem positive : 0 < jac e := abs_pos.mpr (inv_ne_zero (e.toLinearEquiv.isUnit_det'.ne_zero))

theorem map_volume :
    Measure.map e volume = ENNReal.ofReal (jac e) • volume :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.toLinearEquiv.isUnit_det'.ne_zero

theorem embedding : MeasurableEmbedding e :=
  e.toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem change_var {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Euclidean d → E) :
    (∫ ξ, f (e ξ)) = jac e • ∫ ξ, f ξ := by
  rw [← (embedding e).integral_map,map_volume,integral_smul_measure,
    ENNReal.toReal_ofReal (positive e).le]

theorem int_iff {f : Euclidean d → ℝ} :
    Integrable (f ∘ e) volume ↔ Integrable f volume := by
  rw [← (embedding e).integrable_map_iff,map_volume,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (positive e)).ne' ENNReal.ofReal_ne_top]

def factor (p : ℝ) := (1 + ‖e.toContinuousLinearMap‖^2)^p

theorem weight (hp : 0 ≤ p) (ξ : Euclidean d) :
    Bump.weight p (e ξ) ≤ factor e p * Bump.weight p ξ := by
  rw [Bump.weight,Bump.weight,factor,← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  have h := pow_le_pow_left₀ (norm_nonneg _) (e.toContinuousLinearMap.le_opNorm ξ) 2
  rw [mul_pow] at h
  change ‖e ξ‖^2 ≤ _ at h
  nlinarith [sq_nonneg ‖ξ‖,sq_nonneg ‖e.toContinuousLinearMap‖]

end AHT.Examples.Box
