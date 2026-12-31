import AHT.Examples.Domain

/-! Fourier inversion and energy identities for arbitrary elements,
including the construction of a coefficient vector from a spectrum. -/

open MeasureTheory AHT.LowerBound FourierTransform Real
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace

variable {d : ℕ} {p : ℝ} {hp : (d:ℝ) < 2*p}

def wave (t : ℝ) := Complex.exp ((2 * π * t : ℝ) * Complex.I)

theorem wave_add (t s : ℝ) : wave (t+s) = wave t * wave s := by
  simp [wave,mul_add,add_mul,Complex.exp_add]

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_continuous : Continuous wave := by unfold wave; fun_prop

def phase (ξ x : Euclidean d) := wave (inner ℝ ξ x)

theorem phase_norm (ξ x : Euclidean d) : ‖phase ξ x‖ = 1 := wave_norm _

theorem phase_continuous : Continuous (Function.uncurry (phase (d := d))) :=
  wave_continuous.comp (continuous_fst.inner continuous_snd)

def integral (F : Euclidean d → ℂ) (x : Euclidean d) :=
  (∫ ξ, phase ξ x * F ξ).re

def raw (hp : (d:ℝ) < 2*p) (y : Coeff d) : Euclidean d → ℂ := transform hp y

theorem raw_integrable (hp : (d:ℝ) < 2*p) (y : Coeff d) :
    Integrable (raw hp y) volume := L1.integrable_coeFn _

theorem inversion (hp : (d:ℝ) < 2*p) (y : Coeff d) (x : Point d) :
    value hp y x = integral (raw hp y) ((coordinates d).symm x) := by
  change (𝓕 (raw hp y) (-(coordinates d).symm x)).re = _
  rw [Real.fourier_eq',integral]
  simp only [inner_neg_right,neg_mul,mul_neg,neg_neg,phase,wave,smul_eq_mul]

theorem scaled_sq (F : Euclidean d → ℂ) (p : ℝ) (x : Euclidean d) :
    ‖Bump.weight (p/2) x • F x‖ ^ 2 = Fourier.energy p F x := by
  rw [norm_smul,mul_pow,norm_eq_abs,sq_abs,Fourier.energy,Bump.weight,
    ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem weight_cancel (p : ℝ) (x : Euclidean d) (z : ℂ) :
    Bump.weight (-p/2) x • Bump.weight (p/2) x • z = z := by
  rw [smul_smul,Bump.weight,Bump.weight,← Real.rpow_add (by positivity)]
  ring_nf
  simp

theorem recover (hp : (d:ℝ) < 2*p) (y : Coeff d) :
    (fun x => Bump.weight (p/2) x • raw hp y x) =ᵐ[volume] ⇑y := by
  filter_upwards [Lp.coeFn_lpSMul (r := 1) (inverseWeight hp) y,(weight_mem hp).coeFn_toLp]
    with x hx hw
  change Bump.weight (p/2) x • (inverseWeight hp • y : Lp ℂ 1 volume) x = _
  rw [hx,Pi.smul_apply',inverseWeight,hw,smul_comm,weight_cancel]

theorem energy_eq (hp : (d:ℝ) < 2*p) (y : Coeff d) :
    Fourier.energy p (raw hp y) =ᵐ[volume] fun x => ‖y x‖^2 := by
  filter_upwards [recover hp y] with x hx
  rw [← scaled_sq,hx]

theorem energy_integrable (hp : (d:ℝ) < 2*p) (y : Coeff d) :
    Integrable (Fourier.energy p (raw hp y)) volume :=
  ((memLp_two_iff_integrable_sq_norm (Lp.memLp y).aestronglyMeasurable).mp (Lp.memLp y)).congr
    (energy_eq hp y).symm

theorem energy_norm (hp : (d:ℝ) < 2*p) (y : Coeff d) :
    (∫ x, Fourier.energy p (raw hp y) x) = ‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,integral_congr_ae (energy_eq hp y)]
  simp only [real_inner_self_eq_norm_sq]

theorem raw_sq (hp : (d:ℝ) < 2*p) (y : Coeff d) : MemLp (raw hp y) 2 volume := by
  apply (Lp.memLp y).mono (raw_integrable hp y).aestronglyMeasurable
  filter_upwards [recover hp y] with x hx
  conv_rhs => rw [← hx]
  rw [norm_smul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  have h : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [norm_eq_abs]
  exact (Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)).trans
    (le_abs_self _)

theorem encode (hp : (d:ℝ) < 2*p) {F : Euclidean d → ℂ}
    (hm : AEStronglyMeasurable F volume) (hi : Integrable (Fourier.energy p F) volume) :
    ∃ y : Coeff d, raw hp y =ᵐ[volume] F ∧ ‖y‖^2 = ∫ x, Fourier.energy p F x := by
  have hw : Continuous (Bump.weight (p/2) : Euclidean d → ℝ) :=
    (show Continuous (fun x : Euclidean d => (1:ℝ) + ‖x‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  have hh : MemLp (fun x => Bump.weight (p/2) x • F x) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (hw.aestronglyMeasurable.smul hm)]
    simpa only [scaled_sq] using hi
  let y : Coeff d := hh.toLp _
  have he : raw hp y =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) (inverseWeight hp) y,(weight_mem hp).coeFn_toLp,
      hh.coeFn_toLp] with x hx h1 h2
    change (inverseWeight hp • y : Lp ℂ 1 volume) x = _
    rw [hx,Pi.smul_apply',inverseWeight,h1]
    exact (congrArg (Bump.weight (-p/2) x • ·) h2).trans (weight_cancel p x (F x))
  refine ⟨y,he,?_⟩
  rw [← energy_norm hp y]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [Fourier.energy,hx]

end AHT.Examples.Spectrum
