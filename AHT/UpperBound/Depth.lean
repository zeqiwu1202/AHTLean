import AHT.UpperBound.WeightedMean

/-! Remove the artificial dyadic depth from the bounds. -/
open Real
noncomputable section
namespace AHT.Empirical

def depth (C L : ℝ) := ⌈log (C * √L) / log 2⌉₊
def depthConstant (C : ℝ) := ((log C / log 2 + 2)/log 2 + 1/log 2)

theorem depthConstant_pos {C : ℝ} (hc : 1 ≤ C) : 0 < depthConstant C := by
  have ht := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h := log_nonneg hc
  unfold depthConstant
  positivity

theorem depth_le {C L : ℝ} (hc : 1 ≤ C) (hl : 1 ≤ L) :
    C * √L ≤ (2:ℝ)^(depth C L) ∧
    (depth C L:ℝ) + 1 ≤ depthConstant C * log (2*L) := by
  have ht := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc' := zero_lt_one.trans_le hc
  have hl' := zero_lt_one.trans_le hl
  have hl₂ : 1 ≤ C * √L := one_le_mul_of_one_le_of_one_le hc (one_le_sqrt.mpr hl)
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, ← div_le_iff₀ ht]
    exact Nat.le_ceil _
  · have he := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hl₂) ht.le)
    rw [log_mul hc'.ne' (by positivity), log_sqrt hl'.le] at he
    rw [depthConstant, log_mul (by norm_num) hl'.ne']
    unfold depth
    rw [log_mul hc'.ne' (by positivity), log_sqrt hl'.le]
    have hcl := log_nonneg hc
    have hll := log_nonneg hl
    have ha : 0 ≤ (log C / log 2 + 2)/log 2 * log L := by positivity
    have hx : 0 ≤ log L / log 2 := div_nonneg hll ht.le
    have hy : (log C + log L / 2) / log 2 = log C / log 2 + log L / log 2 / 2 := by ring
    have hz : ((log C / log 2 + 2)/log 2 + 1/log 2) * log 2 = log C / log 2 + 2 + 1 := by
      rw [add_mul, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne']
    rw [mul_add, hz, add_mul, one_div, inv_mul_eq_div]
    linarith

def scalarRate (q n L : ℝ) : ℝ :=
  if 1 < q then n^(-1/(1+q))
  else correction q n * √(log (2*L)/n)

def scaleConstant (q C : ℝ) :=
  if 1 < q then Dyadic.factor (exponent q) else √(depthConstant C * 5)

theorem scaleConstant_pos {C : ℝ} (hc : 1 ≤ C) (q : ℝ) : 0 < scaleConstant q C := by
  unfold scaleConstant
  split
  · next h =>
    have hp : (1:ℝ)/2 < exponent q := by
      rw [exponent, if_pos h, lt_div_iff₀ (by linarith : 0 < q+1)]
      linarith
    have hx := rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 4 by norm_num) hp
    rw [← sqrt_eq_rpow, show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)] at hx
    unfold Dyadic.factor
    exact div_pos (by positivity) (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by norm_num at hx; exact hx)))
  · have h := depthConstant_pos hc
    positivity

theorem sumRate_le {C L : ℝ} {n : ℕ} (hc : 1 ≤ C) (hl : 1 ≤ L) (hn : 0 < n) (q : ℝ) :
    correction q n * sumRate q n (depth C L) ≤ scaleConstant q C * scalarRate q n L := by
  by_cases h : 1 < q
  · simp only [sumRate, scaleConstant, scalarRate, if_pos h, correction, if_neg (ne_of_gt h),
      one_mul]
    have hx : exponent q - 1 = -1/(1+q) := by
      rw [exponent, if_pos h, add_comm (1:ℝ)]
      have he : q + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hx]
  · simp only [sumRate, scaleConstant, scalarRate, if_neg h]
    rw [mul_left_comm (√(depthConstant C*5)), ← Real.sqrt_mul
      (mul_nonneg (depthConstant_pos hc).le (by norm_num))]
    apply mul_le_mul_of_nonneg_left _ (correction_pos q hn).le
    apply Real.sqrt_le_sqrt
    rw [← mul_div_assoc, mul_right_comm (depthConstant C)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (depth_le hc hl).2 (by norm_num)) (by positivity)

end AHT.Empirical
