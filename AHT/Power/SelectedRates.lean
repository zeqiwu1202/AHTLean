import AHT.Power.FeasibleAlgebra
import AHT.RES.SelectedRates

/-!
# Applying the selected pair rates of B.13 in B.14

At logarithmic entropy use the positive exponent 1/(2w) and verify
that the resulting adaptive rate eventually equals the original one.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Topology Blocks

def ratio (s : Smoothness) := if s.q = 0 then 2*s.w else 1/s.q

theorem ratio_pos (s : Smoothness) : 0 < ratio s := by
  unfold ratio
  split
  · have := s.wpos
    positivity
  next h => exact one_div_pos.mpr (lt_of_le_of_ne s.hq (Ne.symm h))

theorem effective_rate (s : Smoothness) :
    ∀ᶠ n : ℕ in atTop, s.δ n = rate n (ratio s) s.w := by
  by_cases hq : s.q = 0
  · have hw := s.wpos
    filter_upwards [RES.ll_top.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hl hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp := zero_lt_one.trans_le hn'
    have h₁ : (n:ℝ)^(-1:ℝ) ≤ √(log (log n)) / n := by
      rw [rpow_neg_one,← one_div]
      exact div_le_div_of_nonneg_right (one_le_sqrt.mpr hl) hp.le
    have hh := rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ 2*s.w/(4*s.w+1))
    rw [← rpow_mul hp.le,neg_one_mul] at hh
    rw [s.infinite hq,ratio,if_pos hq,Smoothness.dense,rate,max_eq_left (by linarith : s.w ≤ 2*s.w)]
    have h₂ : (n:ℝ)^((-1:ℝ)/2) ≤ (n:ℝ)^(-(2*s.w/(4*s.w+1))) := by
      apply rpow_le_rpow_of_exponent_le hn'
      field_simp
      linarith
    have h₃ : (n:ℝ)^(-(2*s.w)/(2*s.w+1)) ≤ (n:ℝ)^(-(2*s.w/(4*s.w+1))) := by
      apply rpow_le_rpow_of_exponent_le hn'
      rw [neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h₄ : (n:ℝ)^(-1:ℝ) ≤ (n:ℝ)^((-1:ℝ)/2) :=
      rpow_le_rpow_of_exponent_le hn' (by norm_num)
    rw [max_eq_left (h₂.trans hh),max_eq_left ((h₄.trans h₂).trans hh),
      show -(2*s.w)/(2*(2*s.w)+1) = -(2*s.w/(4*s.w+1)) by ring,
      max_eq_left hh,max_eq_left (h₃.trans hh)]
  · exact .of_forall fun n => by
      rw [ratio,if_neg hq,s.finite (lt_of_le_of_ne s.hq (Ne.symm hq))]

theorem effective_class {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {D : Design I X W Z} {H : Set I} {C : ℝ}
    (s : Smoothness) (hc : 0 ≤ C) (he : Empirical.sieveEntropy D H C s.q) :
    ∃ C' : ℝ, 0 ≤ C' ∧ entropy (D.eval '' H) C' (1/ratio s) := by
  have hp := ratio_pos s
  have hq := one_div_pos.mpr hp
  unfold Empirical.sieveEntropy at he
  split at he
  · exact ⟨_,by exact mul_nonneg hc (by positivity : 0 ≤ 1+1/(1/ratio s)),
      log_entropy_as_power hc hq he⟩
  next h =>
    refine ⟨C,hc,?_⟩
    simpa only [ratio,if_neg h,one_div,inv_inv] using he

namespace Selection
variable {P : Type*} (R : RES.Scan P) (s : Smoothness)

theorem dim_top : Tendsto (fun n => (R.dimension s n:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.cast_le.mpr (R.Jmin n (R.chosen s n)))
    (RES.start_top R.hd R.e)

variable (hw : 3/4 + R.a < s.w)
include hw

theorem grid : ∀ᶠ n : ℕ in atTop, rate n (ratio s) s.w ^ (-(1/s.w)) ≤ R.dimension s n ∧
    (R.dimension s n : ℝ) < 2 * rate n (ratio s) s.w ^ (-(1/s.w)) := by
  filter_upwards [R.dimension_bounds s hw,effective_rate s] with n hn he
  rwa [← he]

theorem square : ∀ᶠ n : ℕ in atTop, (R.dimension s n : ℝ)^2 ≤ n := by
  filter_upwards [((R.selected_small s hw 0).2).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with n hn hp
  rw [rpow_zero,mul_one,div_lt_one (by positivity)] at hn
  exact hn.le

theorem target : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)*s.δ n^2 / √(R.dimension s n) := by
  filter_upwards [R.selected_signal s hw,Parameters.loglog.eventually_ge_atTop 2] with n h hl
  linarith [h.1,h.2.2]

theorem coefficient_small (A : ℝ) (hA : 0 ≤ A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (A * R.amplified n (R.chosen s n)) * √(R.dimension s n) ≤ ε := by
  have ht := ((R.selected_small s hw (1/2)).1).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const he,square R s hw,eventually_gt_atTop (0:ℕ)]
    with n hn hsq hp
  have hj : 1 ≤ (R.dimension s n:ℝ) := by exact_mod_cast (R.Jpos n (R.chosen s n))
  have hj' := zero_lt_one.trans_le hj
  have hl := log_le_log hj' (show (R.dimension s n:ℝ) ≤ n by nlinarith)
  have heq : A * R.amplified n (R.chosen s n) * √(R.dimension s n) =
      A * ((R.dimension s n:ℝ)^(R.a+1) * √(log (R.dimension s n)) / √n) := by
    change A*((R.dimension s n:ℝ)^R.a * √(R.dimension s n * log (R.dimension s n)/n)) * _ = _
    rw [sqrt_div (mul_nonneg hj'.le (log_nonneg hj)),sqrt_mul hj'.le,rpow_add hj',rpow_one]
    rw [show ∀ a b c d e : ℝ, a*(b*(c*d/e))*c = a*(b*c^2*d/e) from by intros; ring,
      sq_sqrt hj'.le]
  rw [heq]
  rw [← sqrt_eq_rpow] at hn
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (by positivity))
      (by positivity)) hA) hn.le

end Selection
end
end AHT.Power
