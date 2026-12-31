import AHT.Examples.HighScale
import AHT.LowerBound.Restriction

/-! A single decaying envelope for frequency shifts of a smooth compact
cutoff. The shift norm is extracted before taking either integral. -/

open MeasureTheory AHT.LowerBound Real SchwartzMap FourierTransform
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Spectrum
open Bump
variable {d : ℕ} {p : ℝ}

structure Envelope (p : ℝ) (h : 𝓢(Euclidean d,ℂ)) where
  v : Euclidean d → ℝ
  nonnegative : ∀ x, 0 ≤ v x
  integrable : Integrable v volume
  square : Integrable (fun x => Bump.weight p x * v x ^ 2) volume
  difference : ∀ x y, ‖y‖ ≤ 1 → ‖h (x-y) - h x‖ ≤ v x * ‖y‖

theorem shifted_estimate (h : 𝓢(Euclidean d,ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Euclidean d, ‖y‖ ≤ 1 →
      ‖h (x-y) - h x‖ ≤ C * Bump.weight (-(k:ℝ)) x * ‖y‖ := by
  let S : Seminorm ℝ 𝓢(Euclidean d,ℂ) := (Finset.Iic ((2*k,1):ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)
  let C := (2:ℝ)^(2*k) * (2^(2*k) * S h)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg (by positivity) (apply_nonneg S h))
  refine ⟨C,hC,?_⟩
  intro x y hy
  have hder (z : Euclidean d) (hz : z ∈ Metric.closedBall x 1) :
      ‖fderiv ℝ h z‖ ≤ C * Bump.weight (-(k:ℝ)) x := by
    have ha := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2*k,1))
      (le_refl (2*k)) (le_refl 1) h z
    rw [norm_iteratedFDeriv_one] at ha
    have hx : ‖x‖ ≤ ‖z‖ + 1 := by
      have hd := Metric.mem_closedBall.mp hz
      rw [dist_comm,dist_eq_norm] at hd
      linarith [norm_sub_norm_le x z]
    have h' : (1 + ‖x‖ ^ 2) ^ k ≤ (2:ℝ)^(2*k) * (1 + ‖z‖)^(2*k) := by
      rw [← mul_pow,pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg z,norm_nonneg x]
    rw [Bump.weight,rpow_neg (by positivity),rpow_natCast,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha (by positivity))
  have he := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.differentiable z) hder (Metric.mem_closedBall_self zero_le_one)
    (show x-y ∈ Metric.closedBall x 1 by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)
  simpa only [sub_right_comm x y x,sub_self,zero_sub,norm_neg] using he

theorem envelope_exists (hp : (d:ℝ) < 2*p) (h : 𝓢(Euclidean d,ℂ)) :
    Nonempty (Envelope p h) := by
  let k := ⌈p⌉₊
  obtain ⟨C,hC,he⟩ := shifted_estimate h k
  have hk : p ≤ (k:ℝ) := Nat.le_ceil p
  have hd : (Module.finrank ℝ (Euclidean d) : ℝ) = d := by simp [Euclidean]
  have hi : Integrable (Bump.weight (-(k:ℝ)) : Euclidean d → ℝ) volume := by
    convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Euclidean d)))
      (r := 2*(k:ℝ)) (by linarith) using 1
    funext x
    unfold Bump.weight
    ring_nf
  refine ⟨⟨fun x => C * Bump.weight (-(k:ℝ)) x,
    fun x => mul_nonneg hC (by unfold Bump.weight; positivity),hi.const_mul _,?_,he⟩⟩
  have hj := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Euclidean d)))
    (r := 2*(2*(k:ℝ)-p)) (by linarith)
  convert hj.const_mul (C^2) using 1
  funext x
  rw [mul_pow,mul_left_comm,Bump.weight,Bump.weight,← rpow_mul_natCast (by positivity),
    ← rpow_add (by positivity)]
  push_cast
  ring_nf

end AHT.Examples.Spectrum
