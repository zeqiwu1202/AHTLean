import AHT.Main.Lower

/-! The simple-null limit and the additivity regime of (1.2).
The equality of rates is eventual, never needed at sizes 0 or 1. -/
open Real Filter
noncomputable section
namespace AHT

def simpleRate (w : ℝ) (n : ℕ) := max (max (denseRate w n)
    ((n / log n) ^ ((-1 : ℝ) / 2) * ((log n) ^ 2)⁻¹))
    ((n / log n) ^ (-1 : ℝ) * (log n)⁻¹)

private theorem logTerm_le {x e a : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x)
    (ha : -e ≤ a) :
    (x / log x) ^ e * ((log x) ^ a)⁻¹ ≤ x ^ e := by
  have hp : 0 < log x := lt_of_lt_of_le zero_lt_one hl
  rw [Real.div_rpow (zero_le_one.trans hx) hp.le, div_eq_mul_inv, ← Real.rpow_neg hp.le,
    mul_assoc]
  apply mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hx) _)
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hl ha

private theorem max_three {x a b w : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x)
    (ha : -1 ≤ a) (hb : -1 ≤ b)
    (had : a ≤ -2 * w / (4 * w + 1)) (hbd : b ≤ -2 * w / (4 * w + 1)) :
    max (max (x ^ (-2 * w / (4 * w + 1))) ((x / log x) ^ a * ((log x) ^ 2)⁻¹))
      ((x / log x) ^ b * (log x)⁻¹) = x ^ (-2 * w / (4 * w + 1)) := by
  have h₁ := logTerm_le (e := a) (a := 2) hx hl (by linarith)
  have h₂ := logTerm_le (e := b) (a := 1) hx hl (by linarith)
  rw [Real.rpow_two] at h₁
  rw [Real.rpow_one] at h₂
  rw [max_eq_left (h₁.trans (Real.rpow_le_rpow_of_exponent_le hx had)),
    max_eq_left (h₂.trans (Real.rpow_le_rpow_of_exponent_le hx hbd))]

theorem simpleRate_eq {w : ℝ} (hw : 0 < w) :
    simpleRate w =ᶠ[atTop] denseRate w := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hl
  refine max_three hn hl (by norm_num) le_rfl ?_ ?_ <;>
    rw [le_div_iff₀ (by positivity)] <;> linarith

theorem smoothRate_eq {s w : ℝ} (hw : 0 < w) (hs : 2 * w ≤ s) :
    lowerRate s w =ᶠ[atTop] denseRate w := by
  have h : 0 < s := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hl
  unfold lowerRate boundaryRate thresholdRate denseRate
  rw [max_eq_left (show w ≤ s by linarith)]
  refine max_three hn hl ?_ ?_ ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem Problem.simple_lower_reduction {P Z : Type*} [MeasurableSpace Z]
    (M : Problem P Z) {α w : ℝ} (hw : 0 < w)
    (dense : M.randomBound (denseRate w) α) : M.lowerBound (simpleRate w) α := by
  obtain ⟨c, hc, hd⟩ := M.lowerBound_of_randomBound dense
  refine ⟨c, hc, ?_⟩
  refine hd.trans_eq (liminf_congr ?_)
  filter_upwards [simpleRate_eq hw] with n hn
  rw [hn]
end AHT
