import AHT.Consequences.Regimes
import AHT.Main.Dominance

/-! # Deterministic comparison of the two displayed rate formulas -/

namespace AHT.Smoothness
noncomputable section

open Filter Real

def gap (n : ℕ) (a b : ℝ) := a ≤ b ∧ b ≤ (log n)^2 * a

theorem gap.max {n : ℕ} {a b c d : ℝ} (h : gap n a b) (k : gap n c d) :
    gap n (max a c) (max b d) :=
  ⟨max_le_max h.1 k.1,max_le
    (h.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))
    (k.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)))⟩

variable (s : Smoothness)

theorem dense_gap : ∀ᶠ n : ℕ in atTop, gap n (denseRate s.w n) (s.dense n) := by
  filter_upwards [eventually_gt_atTop 0,RES.ll_top.eventually (eventually_ge_atTop 1),
    RES.log_top.eventually (eventually_ge_atTop 1)] with n hn hll hl
  have hw := s.wpos
  rw [denseRate,s.dense_split hn,show -1/(2+1/(2*s.w)) = -2*s.w/(4*s.w+1) by
    field_simp; ring]
  have hs : 1 ≤ √(log (log (n:ℝ))) := one_le_sqrt.mpr hll
  refine ⟨le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hs (by positivity)),
    mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
  have hle : √(log (log (n:ℝ))) ≤ log n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hl)]⟩
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow (by positivity) hle (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hl (by rw [div_le_iff₀ (by positivity)]; linarith))

private theorem gap_pow {n : ℕ} {e k : ℝ} (hl : 1 ≤ log n)
    (he : -1 ≤ e) (he' : e ≤ 0) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    gap n (((n:ℝ) / log n)^e * ((log n)^k)⁻¹) ((n:ℝ)^e) := by
  have hp : 0 < log n := zero_lt_one.trans_le hl
  rw [Real.div_rpow (Nat.cast_nonneg n) hp.le,div_eq_mul_inv,← Real.rpow_neg hp.le,mul_assoc]
  constructor
  · apply mul_le_of_le_one_right (by positivity)
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  · rw [mul_left_comm]
    apply le_mul_of_one_le_right (by positivity)
    rw [← mul_assoc,← div_eq_mul_inv,one_le_div (by positivity)]
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hl (by linarith)))
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hl hk'

theorem finite_gap (hq : 0 < s.q) :
    ∀ᶠ n : ℕ in atTop, gap n (lowerRate (1/s.q) s.w n) (s.δ n) := by
  filter_upwards [s.dense_gap,RES.log_top.eventually (eventually_ge_atTop 1)] with n hd hl
  rw [s.finite hq,rate,lowerRate]
  have hp : 0 < 1/s.q := by positivity
  have hw : 0 < max (1/s.q) s.w := hp.trans_le (le_max_left _ _)
  refine gap.max (gap.max hd ?_) ?_
  · rw [boundaryRate,← Real.rpow_two]
    refine gap_pow hl ?_ ?_ (by norm_num) le_rfl
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · unfold thresholdRate
    have h := gap_pow (k := 1) (e := -(1/s.q)/(1/s.q+1)) hl
      (by rw [le_div_iff₀ (by positivity)]; linarith)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) le_rfl (by norm_num)
    simpa only [Real.rpow_one] using h

theorem infinite_gap (hq : s.q = 0) :
    ∀ᶠ n : ℕ in atTop, gap n (simpleRate s.w n) (s.δ n) := by
  have hw := s.wpos
  filter_upwards [s.dense_gap,simpleRate_eq hw,s.classical
    (show s.q ≤ 1/(2*s.w) by rw [hq]; positivity)] with n hd he hu
  rw [he,hu]
  exact hd

end
end AHT.Smoothness
