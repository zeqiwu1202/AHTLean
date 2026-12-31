import AHT.UpperBound.VectorTail

noncomputable section
namespace AHT.Power
open Real
variable {n j k Λ : ℝ}
def fluctuationFactor (Λ : ℝ) := √(2*Λ) + √Λ*(2*Λ)

/-- At t=K the vector bound in B.7(ii) uses fluctuation n K (K+K). -/
theorem fluctuation_bound (hn : 0 < n) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hΛ : 0 < Λ) (hd : k ≤ Λ*j) (hsq : j^2 ≤ n) :
    Net.fluctuation n k (k+k) ≤ fluctuationFactor Λ * √(j/n) := by
  have hj' := zero_lt_one.trans_le hj
  have hk' := zero_lt_one.trans_le hk
  have ht : k+k ≤ (2*Λ)*j := by linarith
  unfold Net.fluctuation fluctuationFactor
  rw [add_mul (√(2*Λ))]
  refine add_le_add ?_ ?_
  · rw [← sqrt_mul (by positivity : 0 ≤ 2*Λ),← mul_div_assoc]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right ht hn.le)
  · have hs : j ≤ √n := by
      simpa only [sqrt_sq hj'.le] using sqrt_le_sqrt hsq
    calc
      _ ≤ √(Λ*j) * ((2*Λ)*√n) / n :=
        div_le_div_of_nonneg_right (mul_le_mul (sqrt_le_sqrt hd)
          (ht.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)
          (by positivity)) hn.le
      _ = _ := by
        rw [sqrt_mul hΛ.le,sqrt_div hj'.le]
        field_simp
        rw [sq_sqrt hn.le]

end AHT.Power
