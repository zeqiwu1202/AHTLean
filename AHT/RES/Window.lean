import AHT.RES.Scan

noncomputable section
open Filter Real
namespace AHT.RES

/-- The comparison function includes log log n. -/
def window (a : ℝ) (n : ℕ) (x : ℝ) :=
  log (log (n : ℝ)) * x * x^a * √(log x / n)

theorem window_sq {x : ℝ} (a : ℝ) (n : ℕ) (hx : 1 ≤ x) :
    window a n x ^ 2 =
      log (log (n : ℝ)) ^ 2 * x^(2*a+2) * log x / n := by
  have hx0 : 0 < x := by linarith
  rw [window, mul_pow, mul_pow, mul_pow, sq_sqrt (div_nonneg (log_nonneg hx) (by positivity)),
    rpow_add hx0, mul_comm 2 a, rpow_mul hx0.le, rpow_two, rpow_two]
  ring

theorem window_scale {x y u a : ℝ} {n : ℕ} (ha : 0 ≤ a)
    (hl : 0 ≤ log (log (n : ℝ))) (hx : 1 ≤ x) (hu : 1 ≤ u) (hy : u*x ≤ y) :
    u * window a n x ≤ window a n y := by
  have hxy := (le_mul_of_one_le_left (by linarith : 0 ≤ x) hu).trans hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  unfold window
  rw [← mul_assoc, ← mul_assoc, mul_left_comm u]
  gcongr

theorem root_ratio {x y : ℝ} (n : ℕ) (hx : 1 ≤ x) (hy : 0 < y) (hyx : y ≤ x*x) :
    √(log y / n) ≤ 2 * √(log x / n) := by
  have ht := log_le_log hy hyx
  rw [log_mul (by linarith) (by linarith)] at ht
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← sqrt_mul (by positivity),
    ← mul_div_assoc]
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [log_nonneg hx]) (by positivity))

theorem window_double {x a : ℝ} {n : ℕ} (hl : 0 ≤ log (log (n : ℝ))) (hx : 2 ≤ x) :
    window a n (2*x) ≤ (4 * (2:ℝ)^a) * window a n x := by
  have hx0 : 0 < x := by linarith
  have hs := root_ratio n (by linarith : 1 ≤ x) (by positivity : 0 < 2*x)
    (mul_le_mul_of_nonneg_right hx hx0.le)
  unfold window
  rw [mul_rpow (by norm_num) hx0.le]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

namespace Scan
variable {P : Type*} (S : Scan P)

def lo := S.C / S.B
def hi := 2 * S.C * S.D / S.c
def cap := 4 * (2:ℝ)^S.a * ((1+S.ρ) / S.lo)

theorem lo_pos : 0 < S.lo := div_pos S.hC S.hB
theorem hi_pos : 0 < S.hi := div_pos (mul_pos (mul_pos (by norm_num) S.hC) S.hD) S.hc
theorem cap_pos : 0 < S.cap := by
  have := S.hρ
  have := S.lo_pos
  unfold cap
  positivity

theorem compare {n : ℕ} (p : P) (i : ℕ)
    (hl : 0 ≤ log (log (n : ℝ))) (hd : S.D ≤ (start S.d S.e n : ℝ)) :
    S.lo * window S.a n (S.J n i) ≤ S.ratio n p i ∧
    S.ratio n p i ≤ S.hi * window S.a n (S.J n i) := by
  have hc := S.hc
  have hB := S.hB
  have hC := S.hC
  have hD := S.hD
  have hs := S.σpos n p i
  have hx : 1 ≤ (S.J n i : ℝ) := by exact_mod_cast S.Jpos n i
  have hx0 : 0 < (S.J n i : ℝ) := by linarith
  have hy : (S.J n i : ℝ) < S.k n i := by exact_mod_cast S.more n i
  have hxy : (S.k n i : ℝ) ≤ S.J n i * (S.J n i : ℝ) :=
    (S.few n i).trans (mul_le_mul_of_nonneg_right (hd.trans
      (Nat.cast_le.mpr (S.Jmin n i))) hx0.le)
  have hr := root_ratio n hx (hx0.trans hy) hxy
  have hr' : √(log (S.J n i : ℝ) / n) ≤ √(log (S.k n i : ℝ) / n) := by gcongr
  unfold ratio lo hi threshold window
  constructor
  · rw [le_div_iff₀ hs, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hB]
    calc
      _ = log (log (n : ℝ)) * (S.C * S.J n i * √(log (S.J n i : ℝ) / n)) *
          (S.σ p (S.J n i) * (S.J n i : ℝ)^S.a) := by ring
      _ ≤ _ := by
        have hu := S.upper p _ (S.Jpos n i)
        gcongr
  · rw [div_le_iff₀ hs, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    calc
      _ ≤ log (log (n : ℝ)) * (S.C * (S.D * S.J n i) *
          (2 * √(log (S.J n i : ℝ) / n))) *
          (S.σ p (S.J n i) * (S.J n i : ℝ)^S.a) := by
        have hu := S.lower p _ (S.Jpos n i)
        have hk := S.few n i
        gcongr
      _ = _ := by ring

end Scan
end AHT.RES
