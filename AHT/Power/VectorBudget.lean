import AHT.Power.Fluctuation
import AHT.Power.Oracle

/-!
# The K-dimensional empirical mean on the selected grid

The critical logarithmic factor is absorbed by the selected dimension.
-/

namespace AHT.Power
noncomputable section
open Real Linear Filter MeasureTheory Empirical

variable {s w n j k Λ : ℝ}

theorem rate_pos (hn : 0 < n) (s w : ℝ) : 0 < rate n s w :=
  (rpow_pos_of_pos hn _).trans_le (le_max_right _ _)

theorem rate_unit (hn : 1 ≤ n) (hs : 0 < s) (hw : 0 < w) : rate n s w ≤ 1 := by
  have hn' := zero_lt_one.trans_le hn
  have hm := hw.trans_le (le_max_right s w)
  have h₁ : √(log (log n)) / n ≤ 1 := by
    rw [div_le_iff₀ hn',one_mul,sqrt_le_left hn'.le]
    exact ((log_le_self (log_nonneg hn)).trans (log_le_self hn'.le)).trans (by nlinarith)
  exact max_le (max_le (rpow_le_one (by positivity) h₁ (by positivity))
    (rpow_le_one_of_one_le_of_nonpos hn
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))))
    (rpow_le_one_of_one_le_of_nonpos hn (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by positivity)))

theorem adaptive_scale (hn : 1 ≤ n) (hs : 0 < s) (hw : 3/4 < w) :
    Scale (1/max s w) 1 n 1 (rate n s w) := by
  have hm : 0 < max s w := hs.trans_le (le_max_left _ _)
  have hn' := zero_lt_one.trans_le hn
  have hd := rate_pos hn' s w
  have hw' : 0 < w := by linarith
  have he := rate_unit hn hs hw'
  refine ⟨by positivity,(div_le_iff₀ hm).mpr (by linarith [le_max_right s w]),
    le_rfl,hn,le_rfl,hd,he,?_,?_⟩
  · rw [inv_le_iff_one_le_mul₀ hn',mul_comm]
    exact rate_lower_bound hn' hw'
  · rw [one_mul]
    exact one_le_rpow_of_pos_of_le_one_of_nonpos hd he (by norm_num)

def vectorFactor (A Λ : ℝ) := 30*A*(fluctuationFactor Λ + 1)

theorem vectorFactor_pos (hΛ : 0 < Λ) {A : ℝ} (hA : 0 < A) : 0 < vectorFactor A Λ := by
  unfold vectorFactor fluctuationFactor
  positivity

theorem critical_bound (hn : 1 ≤ log n) (hk : 1 ≤ k) (hK : 2*k ≤ n)
    (hj : 16*(log n)^3 ≤ j) :
    (1+log n)*√(log (2*k)/n) ≤ √(j/n) := by
  have hp : 0 < n := by linarith
  have hlog := log_le_log (by positivity : 0 < 2*k) hK
  have hpos := log_nonneg (by linarith : 1 ≤ 2*k)
  rw [← sqrt_sq (show 0 ≤ 1 + log n by linarith),← sqrt_mul (sq_nonneg _),← mul_div_assoc]
  apply sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ hp.le
  have hh := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ 1+log n)
    (by linarith : 1+log n ≤ 2*log n) 2) hlog hpos (sq_nonneg _)
  linarith only [hh,hj,pow_nonneg (by linarith : 0 ≤ log n) 3]

theorem vector_budget_at (hn : 0 < n) (hs : 0 < s) (hl : 1 ≤ log n)
    (hΛ : 0 < Λ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hd : k ≤ Λ*j) (hsq : j^2 ≤ n)
    (hsize : 2*Λ ≤ √n) (hpoly : 16*(log n)^3 ≤ j) {A : ℝ} (hA : 0 < A) :
    30*A*(Net.fluctuation n k (k+k) + vectorRate (1/s) n k) ≤
      vectorFactor A Λ * max (√(j/n)) (n^(-s/(s+1))) := by
  have hj' := zero_lt_one.trans_le hj
  have hJ : j ≤ √n := by simpa only [sqrt_sq hj'.le] using sqrt_le_sqrt hsq
  have hK : 2*k ≤ n := by
    have hh := mul_le_mul hsize hJ hj'.le (sqrt_nonneg _)
    rw [mul_self_sqrt hn.le] at hh
    linarith
  have hr : vectorRate (1/s) n k ≤ max (√(j/n)) (n^(-s/(s+1))) := by
    unfold vectorRate
    split
    · exact (critical_bound hl hk hK hpoly).trans (le_max_left _ _)
    rw [show -1/(1+1/s) = -s/(s+1) by field_simp]
    exact le_max_right _ _
  unfold vectorFactor
  rw [mul_assoc (30*A), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((fluctuation_bound hn hj hk hΛ hd hsq).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by unfold fluctuationFactor; positivity)))
    hr) (by positivity)

theorem vector_budget_K (hn : 0 < n) (hs : 0 < s) (hl : 1 ≤ log n)
    (hΛ : 0 < Λ) (hj : 1 ≤ j) (hjk : j ≤ k) (hd : k ≤ Λ*j) (hsq : j^2 ≤ n)
    (hsize : 2*Λ ≤ √n) (hpoly : 16*(log n)^3 ≤ j) {A : ℝ} (hA : 0 < A) :
    30*A*(Net.fluctuation n k (k+k) + vectorRate (1/s) n k) ≤
      vectorFactor A Λ * max (√(j/n)) (n^(-s/(s+1))) ∧
    exp (-k) ≤ exp (-j) ∧ exp (-j) ≤ (n^4)⁻¹ := by
  refine ⟨vector_budget_at hn hs hl hΛ hj (hj.trans hjk) hd hsq hsize hpoly hA,
    exp_le_exp.mpr (neg_le_neg hjk),?_⟩
  rw [exp_neg,inv_le_inv₀ (exp_pos _) (by positivity),← log_le_iff_le_exp (by positivity),
    log_pow]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (log n)^2 by nlinarith)
    (by linarith : 0 ≤ log n)]

end
end AHT.Power
