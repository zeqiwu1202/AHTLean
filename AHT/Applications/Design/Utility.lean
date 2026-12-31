import AHT.Applications.Design.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The two own-price perturbations, using the actual standard normal
distribution function. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Utility

def cdf (x : ℝ) := (gaussianReal 0 1).real (Iic x)

theorem center : cdf 0 = 1/2 := by
  letI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := hit_neg (normal_reflected 1) 0
  rw [neg_zero,hit_cdf] at h
  unfold cdf
  linarith

theorem cdf_integral (x : ℝ) : cdf x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [cdf,measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem cdf_deriv (x : ℝ) : HasDerivAt cdf (gaussianPDFReal 0 1 x) x := by
  have he : cdf = fun y => (∫ t in 0..y, gaussianPDFReal 0 1 t) + cdf 0 := by
    funext y
    rw [cdf_integral y,cdf_integral 0,← intervalIntegral.integral_Iic_sub_Iic
      (integrable_gaussianPDFReal _ _).integrableOn (integrable_gaussianPDFReal _ _).integrableOn,
      sub_add_cancel]
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact he.symm ▸ h.add_const (cdf 0)

def arctanShift (q σ p : ℝ) := -(σ/2) * arctan (2*(p-q)/σ)
def normalShift (q σ p : ℝ) := -(√(2*π)*σ/4) * (cdf (4*(p-q)/σ)-1/2)

def slow (q σ p : ℝ) := (1+4*((p-q)/σ)^2)⁻¹
def fast (q σ p : ℝ) := exp (-8*((p-q)/σ)^2)

variable {σ : ℝ}

theorem arctan_deriv (q p : ℝ) (hσ : 0 < σ) :
    HasDerivAt (arctanShift q σ) (-slow q σ p) p := by
  have h := (((((hasDerivAt_id' p).sub_const q).const_mul 2).div_const σ).arctan).const_mul
    (-(σ/2))
  convert h using 1
  unfold slow
  rw [show 2*(p-q)/σ = 2*((p-q)/σ) by ring,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  field_simp

theorem normal_deriv (q p : ℝ) (hσ : 0 < σ) :
    HasDerivAt (normalShift q σ) (-fast q σ p) p := by
  have hx := (((hasDerivAt_id' p).sub_const q).const_mul 4).div_const σ
  have h := (((cdf_deriv _).comp p hx).sub_const (1/2:ℝ)).const_mul (-(√(2*π)*σ/4))
  convert h using 1
  unfold fast gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  rw [show -((4*(p-q)/σ)^2)/2 = -8*((p-q)/σ)^2 by ring]
  field_simp

theorem bounds (q σ p : ℝ) :
    |arctanShift q σ p| ≤ |σ/2| * (π/2) ∧
    |normalShift q σ p| ≤ |√(2*π)*σ/4| * (1/2) := by
  rw [arctanShift,normalShift,abs_mul,abs_mul,abs_neg,abs_neg]
  refine ⟨mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩) (abs_nonneg _),?_⟩
  have h : cdf (4*(p-q)/σ) ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩) (abs_nonneg _)

theorem value (q σ : ℝ) : arctanShift q σ q = 0 ∧ normalShift q σ q = 0 := by
  simp [arctanShift,normalShift,center]

end Utility
end AHT.Applications.Design
