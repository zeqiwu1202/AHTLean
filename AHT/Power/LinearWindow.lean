import AHT.Power.LinearWidth

/-! Verify the window from the actual three-term rate, uniformly over J. -/
noncomputable section
namespace AHT.Power.Linear
open Real Filter

theorem polynomial_bound (s : Smoothness) (hq : s.q < 1/s.w) {a : ℝ}
    (ha : a ≤ 1/(2+s.q)) (hd : a < 2*s.w/(4*s.w+1)) :
    ∀ᶠ n : ℕ in atTop, s.δ n ≤ (n:ℝ)^(-a) := by
  have hw := s.wpos
  have hq0 := s.hq
  let d := 2*s.w/(4*s.w+1)
  have hp : 0 < d := by unfold d; positivity
  have h : 0 < 1-a/d := sub_pos.mpr ((div_lt_one hp).mpr hd)
  filter_upwards [RES.log_power_small 1 (1/2) h, RES.log_top.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with n hn hl hn0
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn0
  have hn1 := zero_lt_one.trans_le hn'
  rw [one_mul,← sqrt_eq_rpow] at hn
  have hh : √(log (log n)) ≤ (n:ℝ)^(1-a/d) :=
    (sqrt_le_sqrt (log_le_self (by linarith : 0 ≤ log n))).trans hn
  unfold Smoothness.δ Smoothness.dense Smoothness.composite Smoothness.threshold
  rw [min_eq_left hq.le]
  refine max_le (max_le ?_ (rpow_le_rpow_of_exponent_le hn' ?_))
    (rpow_le_rpow_of_exponent_le hn' ?_)
  · refine (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hh hn1.le) hp.le).trans_eq ?_
    rw [← rpow_sub_one hn1.ne',← rpow_mul hn1.le,show (1-a/d-1)*d = -a by field_simp; ring]
  · simpa only [neg_div] using neg_le_neg ha
  · rw [neg_div,neg_le_neg_iff]
    exact ha.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem rough_equality (s : Smoothness) (hq : s.q < 1/s.w) (hr : 1 ≤ s.q) :
    ∀ᶠ n : ℕ in atTop, s.δ n = (n:ℝ)^(-1/(2+s.q)) := by
  have hw := s.wpos
  have h : 1/(2+s.q) < 2*s.w/(4*s.w+1) := by
    have : 1 < 2*s.w*s.q := by nlinarith [s.hw]
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    linarith
  filter_upwards [polynomial_bound s hq le_rfl h] with n hn
  rw [← neg_div] at hn
  refine hn.antisymm ((le_trans ?_ (le_max_right _ _)).trans (le_max_left _ _))
  simp only [Smoothness.composite,min_eq_left hq.le,le_refl]

theorem paper_window (s w Λ : ℝ) (hw : 3/4 < w) (hs : w < s) :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℝ, rate n s w ^ (-(1/w)) ≤ J →
      J ≤ 2 * rate n s w ^ (-(1/w)) → Window (1/s) Λ n J (rate n s w) := by
  have hw' : 0 < w := by linarith
  have hs' := hw'.trans hs
  let S : Smoothness := ⟨w,1/s,hw,by positivity,(div_le_iff₀ hs').mpr (by linarith)⟩
  have hq : S.q < 1/S.w := one_div_lt_one_div_of_lt hw' hs
  have ht : 1/(2+1/S.w) < 2*S.w/(4*S.w+1) := by
    have := S.wpos
    field_simp
    linarith
  have hb := polynomial_bound S hq (one_div_le_one_div_of_le
    (by have := S.hq; positivity) (by linarith)) ht
  have he : 0 < 1/2 - S.exponent := by
    unfold Smoothness.exponent
    rw [sub_pos,div_lt_div_iff₀ (by have := S.wpos; positivity) (by norm_num)]
    linarith [S.hw]
  have heq (n : ℕ) : S.δ n = rate n s w := by
    simpa only [S,one_div,inv_inv] using S.finite (show 0 < S.q by exact one_div_pos.mpr hs') n
  have hr : ∀ᶠ n : ℕ in atTop, 1 < S.q → S.δ n = (n:ℝ)^(-1/(2+S.q)) := by
    by_cases hh : 1 < S.q
    · exact (rough_equality S hq hh.le).mono fun _ h _ => h
    exact .of_forall fun _ h => (hh h).elim
  filter_upwards [hr,hb,S.target_bounds,S.polynomial,
    RES.log_power_small 16 6 (by positivity : 0 < 1/(8*w)), RES.log_top.eventually_ge_atTop 1,
    RES.log_power_small 16 3 (by positivity : 0 < 1/(8*w)),
    RES.log_power_small 2 0 he,RES.log_power_small 1 2 (by norm_num : (0:ℝ) < 1/2),
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2*Λ),
    eventually_gt_atTop 0] with n hrough hd ht' hpol h6 hl hg hsq hlog hΛ hn J hu hv
  rw [←heq] at hu hv ⊢
  have hp : 0 < (n:ℝ) := by positivity
  have hj : 0 < J := lt_of_lt_of_le (rpow_pos_of_pos (S.positive hn) _) hu
  rw [rpow_zero,mul_one,rpow_sub hp,le_div_iff₀ (by positivity),←sqrt_eq_rpow] at hsq
  have hJ := hv.trans ((mul_le_mul_of_nonneg_left ht'.2 (by norm_num : (0:ℝ) ≤ 2)).trans hsq)
  rw [one_mul,←sqrt_eq_rpow,rpow_two] at hlog
  refine ⟨hl,?_,?_,hpol,(pow_le_pow_left₀ hj.le hJ 2).trans_eq (sq_sqrt hp.le),hΛ,?_,?_,hrough⟩
  · rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at hg
    exact hg.trans (ht'.1.trans hu)
  · rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,rpow_natCast] at h6
    exact h6.trans (ht'.1.trans hu)
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div,one_pow,div_le_iff₀ hp,one_mul]
    exact (mul_le_mul hJ hlog (sq_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)
  · rw [le_sqrt (S.positive hn).le (by positivity),le_div_iff₀ hp]
    have hh := rpow_le_rpow (S.positive hn).le hd (by positivity : 0 ≤ 2+1/w)
    change S.δ n ^ (2+1/w) ≤ ((n:ℝ)^(-(1/(2+1/w))))^(2+1/w) at hh
    have hd' := S.positive hn
    rw [← rpow_mul hp.le,neg_mul,one_div_mul_cancel (by positivity : 2+1/w ≠ 0),
      rpow_neg_one,rpow_add hd',rpow_two,← one_div,le_div_iff₀ hp] at hh
    refine le_trans ?_ hu
    rw [rpow_neg hd'.le,← one_div,le_div_iff₀ (by positivity)]
    linarith only [hh]

/-- The same N works for every admissible selected pair. -/
theorem width_small (s w : ℝ) (hw : 3/4 < w) (hs : w < s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℝ, rate n s w ^ (-(1/w)) ≤ J →
      J ≤ 2 * rate n s w ^ (-(1/w)) →
      width n J (rate n s w) ≤ ε * rate n s w := by
  filter_upwards [paper_window s w 1 hw hs, RES.log_top.eventually_ge_atTop (1/ε),
    eventually_gt_atTop 0] with n h hl hn J hJ hJ'
  have W := h J hJ hJ'
  have hd : 0 < rate n s w := (rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _).trans_le
    (le_max_right _ _)
  have hj := hd.trans_le W.bias
  have hp := zero_lt_one.trans_le W.logs
  have h1 := (div_le_iff₀' he).mp hl
  rw [width,div_le_iff₀ (by positivity)]
  have ht := mul_le_mul W.bias h1 zero_le_one hj.le
  linarith only [mul_le_mul_of_nonneg_left ht hd.le]

end AHT.Power.Linear
