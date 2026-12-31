import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! # Fourier energy estimates for coordinate lifts and averages

The functions below are Fourier representatives. Averages use the
Plancherel formula in the integrated variables. The two inequalities
are stated directly in terms of the resulting Fourier integrals.
-/

open Real MeasureTheory
noncomputable section
namespace AHT.Examples.Fourier

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem cauchy {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := f) (g := g) (μ := μ)
    (Filter.Eventually.of_forall hf') (Filter.Eventually.of_forall hg')
    (by simpa using hf) (by simpa using hg)
  simpa only [sqrt_eq_rpow,rpow_two] using h

theorem complex_cauchy {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x)
  simp_rw [norm_mul] at h
  have h' := h.trans (cauchy hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  have h'' := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rwa [mul_pow, sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h''

variable [NormedAddCommGroup X] [NormedAddCommGroup Y] [SFinite μ] [SFinite ν]

def energy (p : ℝ) (f : X → ℂ) (x : X) := (1 + ‖x‖ ^ 2) ^ p * ‖f x‖ ^ 2
def joint (p : ℝ) (f : X × Y → ℂ) (z : X × Y) :=
  (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ p * ‖f z‖ ^ 2

theorem lift {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) {f : X → ℂ} {g : Y → ℂ}
    (hf : Integrable (energy q f) μ) (hg : Integrable (energy p g) ν) :
    ∫ z, joint p (fun w => f w.1 * g w.2) z ∂μ.prod ν ≤
      (∫ x, energy q f x ∂μ) * ∫ y, energy p g y ∂ν := by
  rw [← integral_prod_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_) (hf.mul_prod hg)
    (Filter.Eventually.of_forall fun z => ?_)
  · change 0 ≤ joint p _ z
    unfold joint
    positivity
  simp only [joint,energy,norm_mul, mul_pow]
  rw [mul_mul_mul_comm ((1 + ‖z.1‖ ^ 2) ^ q)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ p := by
      apply rpow_le_rpow (by positivity) _ hp
      nlinarith [mul_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖)]
    _ ≤ _ := by
      rw [mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_le (by simp) hq) (by positivity)

/-- If F is the full Fourier transform and g(η) is the Fourier transform
of the averaging density at -η, the left side is the lower-dimensional
Sobolev energy after averaging. -/
theorem average {p : ℝ} (hp : 0 ≤ p) {F : X × Y → ℂ} {g : Y → ℂ}
    (hF : Integrable (joint p F) (μ.prod ν))
    (hf : MemLp F 2 (μ.prod ν)) (hg : MemLp g 2 ν) :
    ∫ x, energy p (fun x => ∫ y, F (x,y) * g y ∂ν) x ∂μ ≤
      (∫ z, joint p F z ∂μ.prod ν) * ∫ y, ‖g y‖ ^ 2 ∂ν := by
  let B := ∫ y, ‖g y‖ ^ 2 ∂ν
  have hb : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  rw [integral_prod _ hF, ← integral_mul_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
    (hF.integral_prod_left.mul_const B) ?_
  · change 0 ≤ energy p _ x
    unfold energy
    positivity
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hF.prod_right_ae, hi.prod_right_ae,
    hf.aestronglyMeasurable.prodMk_left] with x hx ht hm
  have h := complex_cauchy ((memLp_two_iff_integrable_sq_norm hm).mpr ht) hg
  unfold energy
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 + ‖x‖ ^ 2) ^ p)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_) hx
    (Filter.Eventually.of_forall fun y => ?_)
  · simp only [Pi.zero_apply]
    positivity
  simp only [joint]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) hp) (sq_nonneg _)

end AHT.Examples.Fourier
