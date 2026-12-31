import AHT.Core.AdaptiveRate

/-! # All adaptive rate regimes, including the two equal-exponent boundaries

The coordinate q is the inverse smoothness ratio d_R / p_R, and
w is p_w / d_w. This convention includes the limiting case q = 0.
-/

namespace AHT.Smoothness
noncomputable section
open Filter Real

variable (s : Smoothness) {n : ℕ}

theorem dense_split (hn : 0 < n) :
    s.dense n = (√(log (log (n:ℝ)))) ^ (2*s.w/(4*s.w+1)) *
      (n:ℝ)^(-1/(2+1/(2*s.w))) := by
  have hw := s.wpos
  unfold dense
  rw [Real.div_rpow (by positivity) (by positivity),div_eq_mul_inv,
    ← Real.rpow_neg (by positivity : 0 ≤ (n:ℝ))]
  congr 2
  field_simp
  ring

theorem composite_power (hq : 1/s.w ≤ s.q) (n : ℕ) :
    s.composite n = (n:ℝ)^(-s.w/(2*s.w+1)) := by
  have hw := s.wpos
  rw [composite,min_eq_right hq,show -1/(2+1/s.w) = -s.w/(2*s.w+1) by field_simp]

theorem threshold_root (hq : s.q ≤ 1) (hn : 1 ≤ (n:ℝ)) :
    s.threshold n ≤ (n:ℝ)^((-1:ℝ)/2) := by
  have h := s.hq
  apply rpow_le_rpow_of_exponent_le hn
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem third_le_middle (hq : s.q ≤ 1 + 1/s.w) (hn : 1 ≤ (n:ℝ)) :
    s.threshold n ≤ s.composite n := by
  have h := s.hq
  have hw := s.wpos
  have hm : 0 ≤ min s.q (1/s.w) := le_min h (by positivity)
  apply rpow_le_rpow_of_exponent_le hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total s.q (1/s.w) with he|he
  · rw [min_eq_left he]; linarith
  · rw [min_eq_right he]; linarith

theorem middle_le_third (hq : 1 + 1/s.w ≤ s.q) (hn : 1 ≤ (n:ℝ)) :
    s.composite n ≤ s.threshold n := by
  have h := s.hq
  have hw := s.wpos
  rw [composite,min_eq_right (by linarith : 1 / s.w ≤ s.q),threshold]
  apply rpow_le_rpow_of_exponent_le hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem threshold_boundary (hq : s.q = 1 + 1/s.w) (n : ℕ) :
    s.threshold n = s.composite n := by
  unfold threshold composite
  rw [min_eq_right (by linarith : 1/s.w ≤ s.q),hq]
  congr 2
  ring

theorem switch_lt : 1/(2*s.w) < 1/s.w := by
  have := s.wpos
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem classical (hq : s.q ≤ 1/(2*s.w)) : s.δ =ᶠ[atTop] s.dense := by
  have hw := s.wpos
  have h := s.hq
  filter_upwards [eventually_gt_atTop 0,RES.ll_top.eventually (eventually_ge_atTop 1)]
    with n hn hl
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : s.composite n ≤ s.dense n := by
    rw [s.dense_split hn,composite,min_eq_left (hq.trans s.switch_lt.le)]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (one_le_sqrt.mpr hl) (by positivity)))
    apply Real.rpow_le_rpow_of_exponent_le hn1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [δ,max_eq_left hc,max_eq_left ((s.third_le_middle (by linarith [s.switch_lt]) hn1).trans hc)]

theorem middle_dominates (hq : 1/(2*s.w) < s.q) :
    ∀ᶠ n : ℕ in atTop, s.dense n < s.composite n := by
  have hw := s.wpos
  let r := 2*s.w/(4*s.w+1)
  let a := -1/(2+1/(2*s.w))
  let b := -1/(2+min s.q (1/s.w))
  have hr : 0 < r := by unfold r; positivity
  have hm := lt_min hq s.switch_lt
  have hm' : 0 < min s.q (1/s.w) := (by positivity : 0 < 1/(2*s.w)).trans hm
  have hb : a < b := by
    unfold a b
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  filter_upwards [RES.log_power_small 2 ((1/2)*r) (sub_pos.mpr hb),
    RES.log_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hh hl hn
  have hn' : 0 < (n:ℝ) := by positivity
  have he : (√(log (log (n:ℝ)))) ^ r < (n:ℝ)^(b-a) := by
    have ht : log (log (n:ℝ)) ≤ log n := by linarith [log_le_sub_one_of_pos hl]
    refine (Real.rpow_le_rpow (by positivity) (sqrt_le_sqrt ht) hr.le).trans_lt ?_
    rw [sqrt_eq_rpow,← Real.rpow_mul hl.le]
    have := Real.rpow_pos_of_pos hl ((1/2)*r)
    linarith
  rw [s.dense_split hn]
  change _ * (n:ℝ)^a < (n:ℝ)^b
  exact (mul_lt_mul_of_pos_right he (by positivity : 0 < (n:ℝ)^a)).trans_eq
    (by rw [← Real.rpow_add hn',sub_add_cancel])

theorem middle (hq : 1/(2*s.w) < s.q) (hq' : s.q ≤ 1 + 1/s.w) :
    s.δ =ᶠ[atTop] s.composite := by
  filter_upwards [s.middle_dominates hq,eventually_gt_atTop 0] with n hn hn'
  rw [δ,max_eq_right hn.le,max_eq_left (s.third_le_middle hq' (by exact_mod_cast hn'))]

theorem rough (hq : 1 + 1/s.w ≤ s.q) : s.δ =ᶠ[atTop] s.threshold := by
  filter_upwards [s.middle_dominates (by linarith [s.switch_lt]),eventually_gt_atTop 0]
    with n hn hn'
  rw [δ,max_eq_right hn.le,max_eq_right (s.middle_le_third hq (by exact_mod_cast hn'))]

end
end AHT.Smoothness
