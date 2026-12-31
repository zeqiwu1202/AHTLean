import AHT.Size.Gamma
import AHT.Size.Marginal
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Canonical Gaussian CDF and the chi-square normal comparison -/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology
noncomputable section
namespace AHT.Size.Marginal

theorem normal_integral (x : ℝ) :
    ProbabilityTheory.cdf (gaussianReal 0 1) x = ∫ y in Iic x, gaussianPDFReal 0 1 y := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem normal_primitive :
    ⇑(ProbabilityTheory.cdf (gaussianReal 0 1)) = fun x =>
      ProbabilityTheory.cdf (gaussianReal 0 1) 0 + ∫ y in (0 : ℝ)..x, gaussianPDFReal 0 1 y := by
  have hi := integrable_gaussianPDFReal 0 1
  funext x
  rw [normal_integral, normal_integral, ← intervalIntegral.integral_Iic_sub_Iic
    hi.integrableOn hi.integrableOn]
  ring

theorem normal_deriv (x : ℝ) :
    HasDerivAt (ProbabilityTheory.cdf (gaussianReal 0 1))
      ((√(2 * π))⁻¹ * exp (-(x ^ 2 / 2))) x := by
  have hc : ContinuousAt (gaussianPDFReal 0 1) x := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable (a := 0))
    (stronglyMeasurable_gaussianPDFReal 0 1).stronglyMeasurableAtFilter hc
  rw [normal_primitive]
  have he : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)) := by
    simp [gaussianPDFReal, neg_div]
  rw [← he]
  exact hd.const_add _

def standardNormal : Normal where
  cdf := ProbabilityTheory.cdf (gaussianReal 0 1)
  k := (√(2 * π))⁻¹
  hk := ⟨by positivity, inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith [two_le_pi]))⟩
  deriv := normal_deriv

/-- Translate the classical Berry–Esseen bound at the actual Gamma and
Gaussian measures to the marginal comparison input. -/
theorem chi_normal {s b : ℝ} (hs : 0 < s)
    (be : ∀ t : ℝ,
      |(GammaLaw.law s).real {x | (x - s^2) / s ≤ t} -
        (gaussianReal 0 1).real (Iic (t / √2))| ≤ b / s) (t : ℝ) :
    |standardNormal.cdf (t / √2) - (1 - (GammaLaw.canonical hs).tail t)| ≤ b / s := by
  letI := GammaLaw.probability hs
  have h : {x | (x - s^2) / s ≤ t} = {x | t < (x - s^2) / s}ᶜ := by
    ext x
    simp
  have he := be t
  rw [h, probReal_compl_eq_one_sub (by
    exact measurableSet_lt measurable_const (by fun_prop)),
    GammaLaw.tail_probability hs, ← cdf_eq_real, abs_sub_comm] at he
  exact he

end AHT.Size.Marginal
