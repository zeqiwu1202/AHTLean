import AHT.Geometry.Criterion
import AHT.Covariance.Population
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Isotropy of the uniform probability distribution on the coefficient sphere. -/
noncomputable section
open ContinuousLinearMap Module
open scoped RealInnerProductSpace
namespace AHT.Spectral
variable {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]
open MeasureTheory

structure SphereLaw [MeasurableSpace E] (μ : Measure E) : Prop where
  unit : ∀ᵐ x ∂μ, ‖x‖ = 1
  invariant : ∀ Q : E ≃ₗᵢ[ℝ] E, μ.map Q = μ

namespace SphereLaw
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SphereLaw μ)

include h
omit [FiniteDimensional ℝ E] in
theorem integrable (v : E) : Integrable (fun x => ⟪v,x⟫^2) μ := by
  refine (integrable_const (‖v‖^2)).mono'
    (((continuous_const.inner continuous_id').pow 2).aestronglyMeasurable) ?_
  filter_upwards [h.unit] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hx,mul_one])) _

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem equal {u v : E} (he : ‖u‖ = ‖v‖) :
    (∫ x, ⟪u,x⟫^2 ∂μ) = ∫ x, ⟪v,x⟫^2 ∂μ := by
  let Q := (Submodule.span ℝ {u-v})ᗮ.reflection
  have hv : Q u = v := Submodule.reflection_sub he
  have hi := integral_map Q.continuous.measurable.aemeasurable
    (μ := μ) (f := fun x => ⟪v,x⟫^2)
    ((continuous_const.inner continuous_id').pow 2).aestronglyMeasurable
  rw [h.invariant Q] at hi
  rw [hi]
  simp_rw [← hv,Q.inner_map_map]

theorem unit_variance {v : E} (hv : ‖v‖ = 1) :
    (finrank ℝ E : ℝ) * (∫ x, ⟪v,x⟫^2 ∂μ) = 1 := by
  let b := stdOrthonormalBasis ℝ E
  calc
    _ = ∑ _i : Fin (finrank ℝ E), ∫ x, ⟪v,x⟫^2 ∂μ := by simp
    _ = ∑ i, ∫ x, ⟪b i,x⟫^2 ∂μ :=
      Finset.sum_congr rfl fun i _ => h.equal (hv.trans (b.norm_eq_one i).symm)
    _ = ∫ x, ∑ i, ⟪b i,x⟫^2 ∂μ :=
      (integral_finsetSum _ (fun i _ => h.integrable (b i))).symm
    _ = ∫ _x : E, (1:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.unit] with x hx
      rw [b.sum_sq_inner_right,hx,one_pow]
    _ = _ := by simp

theorem isotropic (v : E) :
    (finrank ℝ E : ℝ) * (∫ x, ⟪v,x⟫^2 ∂μ) = ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hi (x : E) : ⟪v,x⟫^2 = ‖v‖^2 * ⟪u,x⟫^2 := by
    rw [← mul_pow,← real_inner_smul_left]
    simp [u,smul_smul,norm_ne_zero_iff.mpr hv]
  simp_rw [hi]
  rw [integral_const_mul,mul_left_comm,h.unit_variance hu,mul_one]

theorem linear_average (T : E →L[ℝ] F) :
    (finrank ℝ E : ℝ) * (∫ x, ‖T x‖^2 ∂μ) = frobSq T := by
  let b := stdOrthonormalBasis ℝ F
  have he (x : E) : ‖T x‖^2 = ∑ i, ⟪adjoint T (b i),x⟫^2 := by
    simp_rw [adjoint_inner_left,b.sum_sq_inner_right]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => h.integrable _),Finset.mul_sum,← frob_adjoint]
  exact Finset.sum_congr rfl (fun i _ => h.isotropic _)

end SphereLaw
end AHT.Spectral
