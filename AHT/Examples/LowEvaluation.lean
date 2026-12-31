import AHT.Examples.LowScale
import AHT.Examples.Projection

/-! Pointwise recovery of the low-frequency increment on the inner cube. -/

open MeasureTheory AHT.LowerBound Real SchwartzMap FourierTransform
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Spectrum
open Bump
variable {d : ℕ} {p δ : ℝ} {F : Euclidean d → ℂ} {h : 𝓢(Euclidean d,ℂ)}

theorem phase_integrable (x : Euclidean d) (hf : Integrable F volume) :
    Integrable (fun ξ => phase ξ x * F ξ) volume := by
  have hc : Continuous (fun ξ => phase ξ x) :=
    phase_continuous.comp (continuous_id.prodMk continuous_const)
  exact hf.bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (phase_norm _ _).le)

theorem schwartz_inverse (g : 𝓢(Euclidean d,ℂ)) (x : Euclidean d) :
    (∫ t, phase t x * 𝓕 g t) = g x := by
  have he := congrFun (fourierInv_coe (𝓕 g)) x
  rw [fourierInv_fourier_eq,Real.fourierInv_eq_fourier_neg,Real.fourier_eq'] at he
  simpa only [phase,wave,inner_neg_right,neg_mul,mul_neg,neg_neg,smul_eq_mul] using he.symm

theorem translated (x v : Euclidean d) (h : 𝓢(Euclidean d,ℂ)) :
    (∫ t, phase t x * (h (t-v) - h t)) =
      (phase v x - 1) * ∫ t, phase t x * h t := by
  have ht := (h.integrable (μ := volume)).comp_sub_right v
  simp_rw [mul_sub]
  rw [integral_sub (phase_integrable x ht) (phase_integrable x h.integrable),sub_mul,one_mul]
  congr 1
  rw [← integral_add_right_eq_self (fun t => phase t x * h (t-v)) v]
  simp only [add_sub_cancel_right,phase,inner_add_left,wave_add]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem low_eval (z x : Euclidean d) (E : Envelope p h) (hd : 0 < δ)
    (hf : Integrable F volume) (hi : IntegrableOn (cost δ F) (lowRegion d δ) volume)
    (hχ : (∫ t, phase t x * h t) = 1) :
    integral (low z δ F h) x =
      (∫ ξ in lowRegion d δ, phase ξ (z + δ • x) * F ξ).re -
      (∫ ξ in lowRegion d δ, phase ξ z * F ξ).re := by
  have hc : Continuous (fun a : Euclidean d × Euclidean d => phase a.1 x) :=
    phase_continuous.comp (continuous_fst.prodMk continuous_const)
  have hj := (kernel_int E hd z hf.aestronglyMeasurable hi).bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => (phase_norm a.1 x).le)
  rw [← Complex.sub_re,← integral_sub (phase_integrable _ hf).integrableOn
    (phase_integrable _ hf).integrableOn,integral]
  congr 1
  simp_rw [low,← integral_const_mul]
  rw [integral_integral_swap (f := fun t ξ => phase t x * lowKernel z δ F h t ξ) hj]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [lowKernel,← mul_assoc,integral_mul_const,translated,hχ,mul_one]
  rw [phase,phase,phase,real_inner_smul_left,inner_add_right,real_inner_smul_right,wave_add]
  ring

end AHT.Examples.Spectrum
