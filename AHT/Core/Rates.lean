import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Deterministic rate comparisons in the power proof

In (3.4), s = p_R / d_R and w = p_w / d_w. The three terms of the
rate depend on the dimension ratios through distinct exponents.
All logarithms are natural.

The finite ratios are positive. Several inequalities do not require
s > 0. The case p_R = ∞ gives a separate limiting expression.

Each inequality holds pointwise in n. The largest of the three
terms may depend on the sample size, so the proof bounds each
term before taking the maximum. The empirical process estimates
enter the probability bounds in Theorem 3.2.
-/

namespace AHT

noncomputable section

/-- The three terms of (3.4) after dividing powers by their dimensions. -/
def rate (n s w : ℝ) : ℝ :=
  max (max ((Real.sqrt (Real.log (Real.log n)) / n) ^ (2 * w / (4 * w + 1)))
    (n ^ (-(max s w) / (2 * max s w + 1)))) (n ^ (-s / (s + 1)))

/-- A positive term of the maximum supplies a lower bound on a power. -/
private theorem power_lower_bound {n b δ : ℝ} (hn : 0 < n) (hb : 0 < b)
    (h : n ^ ((-1 : ℝ) / b) ≤ δ) : 1 ≤ n * δ ^ b := by
  have hp := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn _).le h hb.le
  rw [← Real.rpow_mul hn.le, div_mul_cancel₀ _ hb.ne', Real.rpow_neg_one] at hp
  exact (mul_inv_cancel₀ hn.ne').symm.le.trans (mul_le_mul_of_nonneg_left hp hn.le)

/-- This bound uses only the middle term of (3.4). -/
theorem rate_lower_bound {n s w : ℝ} (hn : 0 < n) (hw : 0 < w) :
    1 ≤ n * rate n s w ^ (2 + 1 / max s w) := by
  have hm : 0 < max s w := hw.trans_le (le_max_right s w)
  apply power_lower_bound hn (by positivity)
  have he : (-1 : ℝ) / (2 + 1 / max s w) = -(max s w) / (2 * max s w + 1) := by
    field_simp
  rw [he]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

/-- Lemma B.14, Step 1.1, including the boundary s = w. -/
theorem step_one_one {n s w : ℝ} (hn : 0 < n) (hw : 0 < w) (hsw : s ≤ w) :
    1 ≤ n * rate n s w ^ (2 + 1 / w) := by
  simpa only [max_eq_right hsw] using rate_lower_bound (s := s) hn hw

/-- Step 1.1 also uses the upper grid bound of Lemma B.13 to control J/n. -/
theorem grid_bound {n s w J : ℝ} (hn : 0 < n) (hw : 0 < w) (hsw : s ≤ w)
    (hJ : J < 2 * rate n s w ^ (-(1 / w))) :
    J / n ≤ 2 * rate n s w ^ (2 : ℕ) := by
  have hδ : 0 < rate n s w :=
    (Real.rpow_pos_of_pos hn _).trans_le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hp := step_one_one hn hw hsw
  rw [Real.rpow_add hδ, Real.rpow_two] at hp
  rw [Real.rpow_neg hδ.le] at hJ
  apply (div_le_iff₀ hn).mpr
  apply hJ.le.trans
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hδ _)]
  linarith only [hp]

/-- Lemma B.16 assumes w < s. Step 4 uses this bound in its s > 1 proof. -/
theorem lemma_B16_rate {n s w : ℝ} (hn : 0 < n) (hw : 0 < w) (hws : w < s) :
    1 ≤ n * rate n s w ^ (2 + 1 / s) := by
  simpa only [max_eq_left hws.le] using rate_lower_bound (s := s) hn hw

/-- At p_R = ∞ the middle exponent is −1/2 and d_R / p_R is zero. -/
theorem limiting_rate {n a b : ℝ} (hn : 0 < n) :
    1 ≤ n * (max (max a (n ^ ((-1 : ℝ) / 2))) b) ^ (2 : ℝ) := by
  exact power_lower_bound hn (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Exponent in (B.80), with u = d_R / p_R and v = d_w / p_w. -/
theorem chain_exponent {u v : ℝ} (hu : 0 ≤ u) (hv : v < 4 / 3) :
    0 < 1 + 3 * u ^ 2 / 4 - (v / 4) * (2 + 3 * u) := by
  rw [show 1 + 3 * u ^ 2 / 4 - (v / 4) * (2 + 3 * u) =
        (3 * u - 2) ^ 2 / 12 + (4 / 3 - v) * (2 + 3 * u) / 4 by ring]
  have h : 0 < 4 / 3 - v := sub_pos.mpr hv
  positivity

/-- Exponent for the J^(5/4) / √n term after (B.58).
Here s ≤ 1 gives u ≥ 1 and w > 3/4 gives v < 4/3. -/
theorem block_exponent {u v : ℝ} (hu : 1 ≤ u) (hv : v < 4 / 3) :
    1 / 6 < 1 + 3 * u / 2 - 7 * v / 4 := by
  linarith

end

end AHT
