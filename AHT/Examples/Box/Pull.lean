import AHT.Examples.Box.Diagonal
import AHT.Examples.Box.Push

/-! Fourier coefficients of the affine pullback. -/
open MeasureTheory AHT.LowerBound Real FourierTransform
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Box
open Bump FourierSpace Spectrum
variable {d : ℕ} {p : ℝ}

variable (B : Sides d)

theorem inverse_transform (F : Euclidean d → ℂ) (z x : Euclidean d) :
    Spectrum.integral (push (diagonal B) z F) x =
      Spectrum.integral F (z + diagonal B x) := by
  have he (ξ : Euclidean d) : phase (diagonal B ξ) x * push (diagonal B) z F (diagonal B ξ) =
      jac (diagonal B) • (phase ξ (z + diagonal B x) * F ξ) := by
    rw [push_at,mul_smul_comm,phase,dual,phase,phase,inner_add_right,wave_add]
    rw [mul_left_comm,← mul_assoc]
  have h := change_var (diagonal B) (fun ξ => phase ξ x * push (diagonal B) z F ξ)
  simp only [he,integral_smul] at h
  exact congrArg Complex.re ((smul_right_injective ℂ (positive (diagonal B)).ne') h.symm)

theorem fourier_pull (F : Euclidean d → ℂ) (z : Euclidean d) :
    𝓕 (fun x => F (z + diagonal B x)) = push (diagonal B) z (𝓕 F) := by
  funext y
  obtain ⟨ξ,rfl⟩ := (diagonal B).surjective y
  rw [push_at,Real.fourier_eq',Real.fourier_eq',
    ← integral_add_left_eq_self (μ := volume) (fun x => Complex.exp
      ((↑(-2 * π * inner ℝ x ξ) * Complex.I)) • F x) z,
    ← integral_const_mul,← change_var]
  apply integral_congr_ae
  filter_upwards with x
  simp only [← dual,inner_add_left,phase,wave,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  rw [real_inner_comm ξ z]
  congr 3
  push_cast
  ring

def radius (p R : ℝ) := √(jac (diagonal B) * factor (diagonal B) p) * R

theorem pull_norm {f : Point d → ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    fourierNorm p (f ∘ fromCube B) ≤ radius B p (fourierNorm p f) := by
  let F := fun x : Euclidean d => (f x.ofLp : ℂ)
  let z := (coordinates d).symm B.z
  have hi : Integrable (𝓕 F) volume := (𝓕 (toSchwartz hf hc)).integrable
  have he : Integrable (Fourier.energy p (𝓕 F)) volume :=
    (weighted_energy hf hc hd hp (Nat.le_ceil p) (le_refl 1)).1
  have h := energy_push (diagonal B) z _ hp hi he
  rw [← fourier_pull] at h
  have hJ := positive (diagonal B)
  have ht : 0 ≤ factor (diagonal B) p := by unfold factor; positivity
  rw [radius,fourierNorm,fourierNorm,← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h

theorem representation (hp : (d:ℝ) < 2*p) {R : ℝ} (y : Coeff d) (hy : ‖y‖ ≤ R) :
    ∃ v : Coeff d, ‖v‖ ≤ radius B p R ∧ ∀ x, value hp v x = value hp y (fromCube B x) := by
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let z := (coordinates d).symm B.z
  let e := diagonal B
  have hi := raw_integrable hp y
  have hu := energy_integrable hp y
  obtain ⟨v,hv,hs⟩ := encode hp (push_meas e z _ hi) (energy_int e z _ hp' hi hu)
  refine ⟨v,?_,fun x => ?_⟩
  · have hR := (norm_nonneg _).trans hy
    have hJ := positive e
    have hf : 0 ≤ factor e p := by unfold factor; positivity
    change ‖v‖ ≤ √(jac e * factor e p) * R
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs,mul_pow,sq_sqrt (by positivity)]
    refine (energy_push e z _ hp' hi hu).trans ?_
    rw [energy_norm]
    gcongr
  · rw [inversion,inversion,← show z + diagonal B ((coordinates d).symm x) =
        (coordinates d).symm (fromCube B x) from rfl,← inverse_transform]
    apply congrArg Complex.re
    refine integral_congr_ae ?_
    filter_upwards [hv] with ξ hξ
    rw [hξ]

end AHT.Examples.Box
