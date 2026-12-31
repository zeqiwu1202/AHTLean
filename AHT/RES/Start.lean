import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The first sieve dimension in Step 1, including the integer rounding. -/
noncomputable section
open Filter Real
namespace AHT.RES

theorem log_top : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem ll_top : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp log_top

theorem rootlog_top : Tendsto (fun n : ℕ => √(log (n : ℝ))) atTop atTop :=
  tendsto_sqrt_atTop.comp log_top

def prefactor (d e : ℕ) : ℝ := (1 + (d : ℝ) + e) / 2 / √(log 2)

def start (d e n : ℕ) : ℕ :=
  max (2*d+1) ⌊(1 + (d : ℝ) + e) / 2 * √(log ((n : ℝ) / d) / log 2)⌋₊

theorem prefactor_pos (d e : ℕ) : 0 < prefactor d e := by
  have := log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold prefactor
  positivity

theorem start_pos (d e n : ℕ) : 0 < start d e n :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

theorem start_order {d : ℕ} (hd : 0 < d) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      prefactor d e / 4 * √(log (n : ℝ)) ≤ (start d e n : ℝ) ∧
      (start d e n : ℝ) ≤ prefactor d e * √(log (n : ℝ)) := by
  have hp := prefactor_pos d e
  have hlim := rootlog_top.const_mul_atTop hp
  filter_upwards [eventually_gt_atTop 0, log_top.eventually (eventually_ge_atTop (2 * log d)),
    hlim.eventually (eventually_ge_atTop 4),
    hlim.eventually (eventually_ge_atTop ((2*d+1 : ℕ) : ℝ))] with n hn hl h4 hm
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 := log_nonneg hd1
  have hl0 : 0 ≤ log (n : ℝ) := by linarith
  have he : log ((n : ℝ) / d) = log n - log d := log_div (by positivity) (by positivity)
  have hl' : 0 ≤ log ((n : ℝ) / d) := by rw [he]; linarith
  have hs : √(log (n : ℝ)) / 2 ≤ √(log ((n : ℝ) / d)) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, sq_sqrt hl0, sq_sqrt hl', he]
    linarith
  have hf : (1 + (d : ℝ) + e) / 2 * √(log ((n : ℝ) / d) / log 2) =
      prefactor d e * √(log ((n : ℝ) / d)) := by
    rw [sqrt_div hl', prefactor]
    ring
  rw [start, hf, Nat.cast_max]
  constructor
  · apply le_trans _ (le_max_right _ _)
    linarith [Nat.lt_floor_add_one (prefactor d e * √(log ((n : ℝ) / d))),
      mul_le_mul_of_nonneg_left hs hp.le]
  · apply max_le hm
    refine (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt ?_) hp.le)
    rw [he]
    linarith

theorem start_top {d : ℕ} (hd : 0 < d) (e : ℕ) :
    Tendsto (fun n => (start d e n : ℝ)) atTop atTop := by
  exact tendsto_atTop_mono' _ ((start_order hd e).mono (fun _ h => h.1))
    (rootlog_top.const_mul_atTop (div_pos (prefactor_pos d e) (by norm_num)))

/-- Any fixed power of a logarithm is negligible relative to any positive power. -/
theorem log_power_small (C r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, C * log (n : ℝ) ^ r ≤ (n : ℝ) ^ s := by
  have h := ((isLittleO_log_rpow_rpow_atTop r hs).const_mul_left C).bound one_pos
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with n hn
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) s)] at hn
  exact (le_abs_self _).trans hn

theorem start_small {d : ℕ} (hd : 0 < d) (e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, log (start d e n : ℝ) ≤ δ * log (n : ℝ) := by
  filter_upwards [start_order hd e, eventually_gt_atTop 0,
    log_power_small (prefactor d e) (1/2) hδ] with n h hn ht
  have hb : 0 < (start d e n : ℝ) := by exact_mod_cast start_pos d e n
  rw [← log_rpow (by positivity : (0 : ℝ) < n)]
  rw [← sqrt_eq_rpow] at ht
  exact log_le_log hb (h.2.trans ht)

end AHT.RES
