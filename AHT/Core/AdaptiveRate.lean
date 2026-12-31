import AHT.Core.Rates
import AHT.RES.Start

/-! Formula (3.4), using inverse smoothness q=d_R/p_R, including q=0. -/
noncomputable section
open Filter Real
open scoped Topology
namespace AHT

structure Smoothness where
  w : ℝ
  q : ℝ
  hw : 3/4 < w
  hq : 0 ≤ q
  upper : q ≤ 4/3

namespace Smoothness
variable (s : Smoothness)

def dense (n : ℕ) := (√(log (log (n : ℝ))) / n)^(2*s.w/(4*s.w+1))
def composite (n : ℕ) := (n:ℝ)^(-1/(2+min s.q (1/s.w)))
def threshold (n : ℕ) := (n:ℝ)^(-1/(1+s.q))
def δ (n : ℕ) := max (max (s.dense n) (s.composite n)) (s.threshold n)
def target (n : ℕ) := s.δ n ^ (-(1/s.w))
def exponent := 2/(4*s.w+1)

theorem wpos : 0 < s.w := by linarith [s.hw]
theorem exp_pos : 0 < s.exponent := by have := s.wpos; unfold exponent; positivity

theorem finite (hq : 0 < s.q) (n : ℕ) : s.δ n = rate n (1/s.q) s.w := by
  have hw := s.wpos
  unfold δ dense composite threshold rate
  rw [show -(1/s.q)/(1/s.q+1) = -1/(1+s.q) by field_simp]
  rcases le_total (1/s.q) s.w with h | h
  · rw [max_eq_right h, min_eq_right (by
      rw [div_le_iff₀ hw,mul_comm]; rwa [div_le_iff₀ hq] at h)]
    rw [show -s.w/(2*s.w+1) = -1/(2+1/s.w) by field_simp]
  · rw [max_eq_left h, min_eq_left (by
      rw [le_div_iff₀ hw,mul_comm]; rwa [le_div_iff₀ hq] at h)]
    rw [show -(1/s.q)/(2*(1/s.q)+1) = -1/(2+s.q) by field_simp]

theorem infinite (hq : s.q = 0) (n : ℕ) :
    s.δ n = max (max (s.dense n) ((n:ℝ)^((-1:ℝ)/2))) ((n:ℝ)^(-1:ℝ)) := by
  have hw := s.wpos
  simp only [δ,composite,threshold,hq,min_eq_left (by positivity : 0 ≤ 1/s.w),
    add_zero,div_one]

theorem positive {n : ℕ} (hn : 0 < n) : 0 < s.δ n :=
  (rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _).trans_le (le_max_right _ _)

theorem dense_le (n : ℕ) : s.dense n ≤ s.δ n :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem polynomial : ∀ᶠ n : ℕ in atTop, s.δ n ≤ (n:ℝ)^(-(1/8:ℝ)) := by
  have hw := s.wpos
  have hq := s.hq
  have hm : 0 ≤ min s.q (1/s.w) := le_min hq (by positivity)
  filter_upwards [RES.log_top.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hl hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have hu : √(log (log (n:ℝ))) / n ≤ (n:ℝ)^(-(1/2:ℝ)) := by
    have hx := sqrt_le_sqrt (show log (log (n:ℝ)) ≤ n by
      linarith [log_le_sub_one_of_pos hl,log_le_sub_one_of_pos hn0])
    refine (div_le_div_of_nonneg_right hx hn0.le).trans_eq ?_
    rw [sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg_one,← rpow_add hn0]
    norm_num
  apply max_le
  · apply max_le
    · apply (rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ 2*s.w/(4*s.w+1))).trans
      rw [← rpow_mul hn0.le]
      apply rpow_le_rpow_of_exponent_le hn1
      field_simp
      linarith [s.hw]
    · apply rpow_le_rpow_of_exponent_le hn1
      rw [div_le_iff₀ (by positivity : 0 < 2+min s.q (1/s.w))]
      linarith [min_le_left s.q (1/s.w), s.upper]
  · apply rpow_le_rpow_of_exponent_le hn1
    rw [div_le_iff₀ (by positivity : 0 < 1+s.q)]
    linarith [s.upper]

theorem tends_zero : Tendsto s.δ atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop)
    ?_ s.polynomial
  filter_upwards [eventually_gt_atTop 0] with n hn using (s.positive hn).le

theorem target_bounds : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(1/(8*s.w)) ≤ s.target n ∧ s.target n ≤ (n:ℝ)^s.exponent := by
  have hw := s.wpos
  filter_upwards [s.polynomial, eventually_gt_atTop 0,
    RES.ll_top.eventually (eventually_ge_atTop 1)] with n hp hn hl
  have hd := s.positive hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have he := rpow_le_rpow_of_nonpos hd hp (by linarith [one_div_pos.mpr hw] : -(1/s.w) ≤ 0)
  rw [← rpow_mul hn0.le,show -(1/8:ℝ) * -(1/s.w) = 1/(8*s.w) by ring] at he
  refine ⟨he,?_⟩
  have hlow : (n:ℝ)^(-1:ℝ) ≤ √(log (log (n:ℝ))) / n := by
    rw [rpow_neg_one,← one_div]
    exact div_le_div_of_nonneg_right (one_le_sqrt.mpr hl) hn0.le
  have ha := (rpow_le_rpow (by positivity) hlow
    (by positivity : 0 ≤ 2*s.w/(4*s.w+1))).trans (s.dense_le n)
  have hh := rpow_le_rpow_of_nonpos (by positivity) ha
    (by linarith [one_div_pos.mpr hw] : -(1/s.w) ≤ 0)
  rw [← rpow_mul (by positivity), ← rpow_mul hn0.le,
    show (-1:ℝ) * (2*s.w/(4*s.w+1) * -(1/s.w)) = s.exponent by
      unfold exponent; field_simp] at hh
  exact hh

end Smoothness
end AHT
