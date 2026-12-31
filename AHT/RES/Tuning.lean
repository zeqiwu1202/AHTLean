import AHT.RES.Scan

/-! Deterministic finite-sample tuning in the remark after Step 3. -/
noncomputable section
open Filter Real
namespace AHT.RES.Scan
variable {P : Type*} (S : Scan P)

def pilot (n : ℕ) : ℝ :=
  3 * (n : ℝ) ^ (1/4 : ℝ) / (4 * log (log n) * S.k n 0 * √(log (S.k n 0)))

def tuning (n : ℕ) : ℝ := min 1 (S.pilot n)
def scale (n : ℕ) : ℝ := (n : ℝ) ^ (1/4 : ℝ) /
    (√(log (n : ℝ)) * log (log n) * √(log (log n)))

theorem log_first :
    ∀ᶠ n : ℕ in atTop,
      prefactor S.d S.e / 4 * √(log n) ≤ (S.k n 0 : ℝ) ∧
      (S.k n 0 : ℝ) ≤ S.D * prefactor S.d S.e * √(log n) ∧
      log (log n) / 4 ≤ log (S.k n 0) ∧ log (S.k n 0) ≤ log (log n) := by
  have hd := S.hD
  have hp := prefactor_pos S.d S.e
  filter_upwards [start_order S.hd S.e,log_top.eventually (eventually_gt_atTop 0),
    ll_top.eventually (eventually_ge_atTop (-4*log (prefactor S.d S.e / 4))),
    ll_top.eventually (eventually_ge_atTop (2*log (S.D*prefactor S.d S.e)))] with n hs hn ha hb
  have hl : prefactor S.d S.e / 4 * √(log n) ≤ (S.k n 0 : ℝ) := by
    have := (Nat.cast_le.mpr (S.more n 0).le : (S.J n 0 : ℝ) ≤ _)
    rw [Jreal,pow_zero,mul_one] at this
    exact hs.1.trans this
  have hu : (S.k n 0 : ℝ) ≤ S.D * prefactor S.d S.e * √(log n) := by
    have := S.few n 0
    rw [Jreal,pow_zero,mul_one] at this
    rw [mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left hs.2 hd.le)
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log (lt_of_lt_of_le (by positivity) hl) hu
  rw [log_mul (by positivity) (by positivity),log_sqrt hn.le] at h₁ h₂
  exact ⟨hl,hu,by linarith, by linarith⟩

theorem pilot_order :
    ∀ᶠ n : ℕ in atTop, 3 / (4 * (S.D * prefactor S.d S.e)) * scale n ≤ S.pilot n ∧
      S.pilot n ≤ 6 / prefactor S.d S.e * scale n := by
  have hd := S.hD
  have hp := prefactor_pos S.d S.e
  filter_upwards [S.log_first, log_top.eventually (eventually_gt_atTop 0),
    ll_top.eventually (eventually_gt_atTop 0)] with n h hn hl
  obtain ⟨ha,hb,hc,hd'⟩ := h
  have hk := lt_of_lt_of_le (by positivity) ha
  have hk' := lt_of_lt_of_le (by positivity) hc
  have hs := sqrt_le_sqrt hc
  rw [sqrt_div hl.le,show √(4:ℝ) = 2 by exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hs
  unfold pilot scale
  constructor
  · rw [div_mul_div_comm]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc
      _ ≤ 4 * log (log n) * (S.D * prefactor S.d S.e * √(log n)) * √(log (log n)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 3 * (n : ℝ) ^ (1/4 : ℝ) /
          (4 * log (log n) * (prefactor S.d S.e / 4 * √(log n)) * (√(log (log n))/2)) := by
            gcongr
      _ = _ := by ring

theorem scale_top : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [log_top.eventually (eventually_ge_atTop 1),
    ll_top.eventually (eventually_gt_atTop 0),
    log_power_small (max 0 x) 2 (by norm_num : (0:ℝ) < 1/4)] with n hn hl ht
  unfold scale
  rw [le_div_iff₀ (by positivity)]
  have hm := (log_le_sub_one_of_pos (by linarith : 0 < log (n:ℝ))).trans (sub_le_self _ zero_le_one)
  refine le_trans (mul_le_mul_of_nonneg_right (le_max_right 0 x) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (le_max_left ..)) ht
  calc
    _ ≤ √(log n) * log n * √(log n) := by gcongr
    _ = _ := by rw [rpow_two,mul_right_comm,← sq,sq_sqrt (by linarith),sq]

theorem pilot_top : Tendsto S.pilot atTop atTop :=
  tendsto_atTop_mono' _ (S.pilot_order.mono fun _ h => h.1)
    (scale_top.const_mul_atTop (by have := S.hD; have := prefactor_pos S.d S.e; positivity))

theorem tuning_eq_one : ∀ᶠ n : ℕ in atTop, S.tuning n = 1 :=
  (S.pilot_top.eventually (eventually_ge_atTop 1)).mono fun _ h => min_eq_left h

end AHT.RES.Scan
