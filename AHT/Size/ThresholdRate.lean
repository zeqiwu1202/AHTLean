import AHT.Size.Fit
import AHT.UpperBound.WeightedThreshold
import AHT.RES.Start

/-! # Lemma B.7 at t = J and the two dimensions L = K, 1 -/

open Filter Real MeasureTheory
noncomputable section
namespace AHT.Size.Threshold

theorem log_rate :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → L ≤ n →
      (1 + log (n : ℝ)) * √(log (2*L) / n) ≤ (n : ℝ)^(-(3/7 : ℝ)) := by
  filter_upwards [RES.log_power_small 4 (3/2) (by norm_num : (0 : ℝ) < 1/14),
    logN.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with n hp hl hn
  intro L hL hL'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) < n := by linarith
  have hz : 0 < log (n : ℝ) := by linarith
  have hh : log (2*L) ≤ 4 * log (n : ℝ) := by
    have h := log_le_log (by linarith : (0:ℝ) < 2*L) (mul_le_mul hn' hL' (by linarith) hx.le)
    rw [log_mul hx.ne' hx.ne'] at h
    linarith
  calc
    _ ≤ 2 * log (n : ℝ) * √(4 * log (n : ℝ) / n) := by gcongr; linarith
    _ = 4 * log (n : ℝ) ^ (3/2:ℝ) / √(n : ℝ) := by
      rw [sqrt_div (by positivity), sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
        show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)], show (3/2:ℝ) = (1/2:ℝ)+1 by norm_num,
        rpow_add_one hz.ne', ← sqrt_eq_rpow]
      ring
    _ ≤ (n : ℝ)^(1/14 : ℝ) / √(n : ℝ) := div_le_div_of_nonneg_right hp (sqrt_nonneg _)
    _ = _ := by rw [sqrt_eq_rpow, ← rpow_sub hx]; norm_num

theorem vector_rate :
    ∀ᶠ n : ℕ in atTop, ∀ q L : ℝ, 0 ≤ q → q ≤ 4/3 → 1 ≤ L → L ≤ n →
      Empirical.vectorRate q n L ≤ (n : ℝ)^(-(3/7 : ℝ)) := by
  filter_upwards [log_rate, eventually_ge_atTop 1] with n h hn
  intro q L hq hq' hL hL'
  unfold Empirical.vectorRate
  split
  · exact h L hL hL'
  · refine rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 + q)]
    linarith

def factor (D : ℝ) := √(D + 1) + √D * (D + 1)

theorem fluctuation {D L s n : ℝ} (hd : 1 ≤ D) (hl : 0 ≤ L) (hs : 0 < s)
    (hn : 0 < n) (hL : L ≤ D * s^2) (hj : s^2 ≤ √n) :
    Net.fluctuation n L (L + s ^ 2) ≤ factor D * (s / √n) := by
  have hd' : 0 < D := by linarith
  have hs' : L + s ^ 2 ≤ (D+1) * s ^ 2 := by linarith
  have hu : √L ≤ √D * s := by
    simpa only [sqrt_mul hd'.le, sqrt_sq hs.le] using sqrt_le_sqrt hL
  rw [Net.fluctuation, factor, add_mul]
  apply add_le_add
  · refine (sqrt_le_sqrt (div_le_div_of_nonneg_right hs' hn.le)).trans_eq ?_
    rw [sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_sq hs.le, mul_div_assoc]
  · calc
      _ ≤ √D * s * ((D+1) * √n) / n := by gcongr; exact hs'.trans (by gcongr)
      _ = _ := by
        have hx : √n ≠ 0 := by positivity
        rw [div_eq_iff hn.ne']
        calc
          _ = √D * (D + 1) * (s / √n) * (√n)^2 := by field_simp
          _ = _ := by rw [sq_sqrt hn.le]

theorem budget :
    ∀ᶠ n : ℕ in atTop, ∀ q L D s : ℝ, 0 ≤ q → q ≤ 4/3 → 1 ≤ L → L ≤ n →
      1 ≤ D → 0 < s → L ≤ D * s^2 → s^2 ≤ √(n : ℝ) →
      Net.fluctuation n L (L + s ^ 2) + Empirical.vectorRate q n L ≤
        (factor D + 1) * Row.rate n s := by
  filter_upwards [vector_rate, eventually_gt_atTop 0] with n hv hn
  intro q L D s hq hq' hL hL' hd hs hu hj
  have hf : 0 ≤ factor D := by unfold factor; positivity
  refine (add_le_add (fluctuation hd (zero_le_one.trans hL) hs
    (by positivity : (0:ℝ)<n) hu hj) (hv q L hq hq' hL hL')).trans ?_
  rw [add_mul, one_mul, Row.rate]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hf)
    (le_add_of_nonneg_right (by positivity))

end AHT.Size.Threshold
