import AHT.UpperBound.Counts
import Mathlib.Algebra.Order.Field.GeomSum

/-! Summing the conditional Han bounds. A geometric sum removes the
dependence on H when p_R < d_R. At and above the boundary the Cauchy
bound only incurs the square root of the number of cells. -/
open Finset MeasureTheory Real
noncomputable section
namespace AHT.Dyadic

def factor (p : ℝ) := (5 : ℝ)^p / (1 - 2 / (4:ℝ)^p)

private theorem geometric {p : ℝ} (hp : 1/2 < p) (H : ℕ) :
    ∑ j ∈ range (H+1), (2:ℝ)^j * (5 / (4:ℝ)^j)^p ≤ factor p := by
  let r := 2 / (4:ℝ)^p
  have hr : 0 < r := by unfold r; positivity
  have hs : r < 1 := by
    apply (div_lt_one (by positivity)).mpr
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) hp
    rwa [← sqrt_eq_rpow, show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num), show (2:ℝ)^2 = 4 by norm_num] at h
  have he (j : ℕ) : (2:ℝ)^j * (5 / (4:ℝ)^j)^p = 5^p * r^j := by
    rw [div_rpow (by norm_num) (by positivity), ← rpow_natCast_mul (by norm_num),
      mul_comm (j : ℝ), rpow_mul_natCast (by norm_num)]
    unfold r
    rw [div_pow]
    ring
  simp_rw [he]
  rw [← mul_sum, factor, le_div_iff₀ (sub_pos.mpr hs), mul_assoc, geom_sum_mul_of_le_one hs.le]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem rough {p : ℝ} (hp : 1/2 < p) {n : ℝ} (hn : 0 < n)
    {H : ℕ} {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hs : ∑ j ∈ range (H+1), (4:ℝ)^j * P j ≤ 5) :
    (∑ j ∈ range (H+1), (2:ℝ)^j * (n * P j)^p) / n ≤ factor p * n^(p-1) := by
  have hp' : 0 ≤ p := by linarith
  have hu (j : ℕ) (hj : j ∈ range (H+1)) : P j ≤ 5 / (4:ℝ)^j :=
    (le_div_iff₀' (by positivity)).mpr ((single_le_sum
      (f := fun i => (4:ℝ)^i * P i)
      (fun k _ => mul_nonneg (by positivity) (hP k)) hj).trans hs)
  rw [rpow_sub hn, rpow_one, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  calc
    _ ≤ ∑ j ∈ range (H+1), 2^j * (5 / (4:ℝ)^j)^p * n^p := by
      apply sum_le_sum
      intro j hj
      rw [mul_comm n, mul_rpow (hP j) hn.le, ← mul_assoc]
      gcongr
      · exact hP j
      · exact hu j hj
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (geometric hp H) (by positivity)

theorem smooth {n : ℝ} (hn : 0 < n)
    {H : ℕ} {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hs : ∑ j ∈ range (H+1), (4:ℝ)^j * P j ≤ 5) :
    (∑ j ∈ range (H+1), (2:ℝ)^j * √(n * P j)) / n ≤ √(((H:ℝ)+1)*5/n) := by
  have h := sum_mul_sq_le_sq_mul_sq (range (H+1)) (fun _ => (1:ℝ))
    (fun j => (2:ℝ)^j * √(n * P j))
  have he (j : ℕ) : ((2:ℝ)^j * √(n * P j))^2 = n * ((4:ℝ)^j * P j) := by
    rw [mul_pow, sq_sqrt (mul_nonneg hn.le (hP j)), ← pow_mul, mul_comm j, pow_mul]
    ring
  simp only [one_mul, one_pow, he, sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, ← mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs hn.le) (by positivity))
  rw [div_le_iff₀ hn]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  exact h'.trans_eq (by field_simp)

end AHT.Dyadic
