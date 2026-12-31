import AHT.RES.Selected

/-! Lemma B.13 (iii) and (iv). -/
noncomputable section
open Filter Real
open scoped Topology
namespace AHT
namespace Smoothness
variable (s : Smoothness)

def signal (n : ℕ) := (n:ℝ) * s.δ n ^ (2+1/(2*s.w))

theorem signal_min {n : ℕ} (hn : 0 < n) : √(log (log (n:ℝ))) ≤ s.signal n := by
  have hw := s.wpos
  have he := rpow_le_rpow (show 0 ≤ s.dense n by unfold dense; positivity)
    (s.dense_le n) (show 0 ≤ 2+1/(2*s.w) by positivity)
  rw [dense, ← rpow_mul (by positivity),
    show 2*s.w/(4*s.w+1)*(2+1/(2*s.w)) = 1 by field_simp; ring,rpow_one] at he
  exact (div_le_iff₀' (by positivity : (0:ℝ) < n)).mp he

theorem signal_identity {n : ℕ} (hn : 0 < n) :
    s.signal n * √(s.target n) = (n:ℝ) * s.δ n ^ 2 := by
  have hd := s.positive hn
  rw [signal,target,sqrt_eq_rpow,← rpow_mul hd.le,mul_assoc,← rpow_add hd,
    show 2+1/(2*s.w) + -(1/s.w)*(1/2) = 2 by ring,rpow_two]

theorem signal_order {n : ℕ} {J : ℝ} (hn : 0 < n) (hj : 0 < J)
    (hlo : s.target n ≤ J) (hhi : J < 2*s.target n) :
    (1/2) * s.signal n ≤ (n:ℝ)*s.δ n^2 / √J ∧
    (n:ℝ)*s.δ n^2 / √J ≤ s.signal n := by
  have hd := s.positive hn
  have hp : 0 < s.signal n := by unfold signal; positivity
  have hr : √J ≤ 2*√(s.target n) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt hj.le,mul_pow,
      sq_sqrt (by unfold target; positivity)]
    linarith
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), ← s.signal_identity hn]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hr hp.le],
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlo) hp.le⟩

end Smoothness
namespace RES

theorem dimension_log_small {J : ℕ → ℕ} {r t u : ℝ} (h : r*u < t) (hu : 0 < u)
    (hj : ∀ᶠ n : ℕ in atTop, (J n : ℝ) ≤ 2*(n:ℝ)^r) (c : ℝ) :
    Tendsto (fun n => (J n:ℝ)^u * log (n:ℝ)^c / (n:ℝ)^t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hp := half_pos hε
  filter_upwards [hj,log_power_small ((2:ℝ)^u/(ε/2)) c (sub_pos.mpr h),
    log_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n hn hl hg hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have hh := (Real.rpow_le_rpow (by positivity) hn hu.le)
  rw [mul_rpow (by norm_num) (by positivity),← rpow_mul (by positivity)] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hl
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2:ℝ)^u * (n:ℝ)^(r*u) * log (n:ℝ)^c := by gcongr
    _ = 2^u * log (n:ℝ)^c * (n:ℝ)^(r*u) := by ring
    _ ≤ (n:ℝ)^(t-r*u) * (ε/2) * (n:ℝ)^(r*u) := by gcongr
    _ = _ := by rw [mul_comm _ (ε/2),mul_assoc,← rpow_add (by positivity),sub_add_cancel]

namespace Scan
variable {P : Type*} (S : Scan P) (s : Smoothness) (hw : 3/4 + S.a < s.w)

include hw

theorem selected_signal :
    ∀ᶠ n in atTop,
      (1/2) * s.signal n ≤ (n:ℝ)*s.δ n^2 / √(S.dimension s n : ℝ) ∧
      (n:ℝ)*s.δ n^2 / √(S.dimension s n : ℝ) ≤ s.signal n ∧
      √(log (log (n:ℝ))) ≤ s.signal n := by
  filter_upwards [S.dimension_bounds s hw,eventually_gt_atTop 0] with n h hn
  have hp : 0 < (S.dimension s n : ℝ) := by unfold dimension; exact_mod_cast S.Jpos ..
  exact ⟨(s.signal_order hn hp h.1 h.2).1,(s.signal_order hn hp h.1 h.2).2,s.signal_min hn⟩

theorem selected_small (c : ℝ) :
    Tendsto (fun n => (S.dimension s n:ℝ)^(S.a+1) * log (n:ℝ)^c / √(n:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (S.dimension s n:ℝ)^2 * log (n:ℝ)^c / n) atTop (𝓝 0) := by
  have hJ : ∀ᶠ n in atTop, (S.dimension s n:ℝ) ≤ 2*(n:ℝ)^s.exponent := by
    filter_upwards [S.dimension_bounds s hw,s.target_bounds] with n h ht
    exact h.2.le.trans (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
  have h := S.margin s hw
  unfold β at h
  constructor
  · simp_rw [sqrt_eq_rpow]
    exact dimension_log_small (by linarith) (by linarith [S.ha]) hJ c
  · have hm : s.exponent*2 < 1 := by linarith [mul_nonneg s.exp_pos.le S.ha]
    simpa only [rpow_one,rpow_two] using dimension_log_small hm (by norm_num) hJ c

end Scan
end RES
end AHT
