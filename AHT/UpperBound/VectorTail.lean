import AHT.UpperBound.Net
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Lemma B.7(ii), probability transfer from each fixed direction to all
directions. All probabilities may be outer probabilities. -/
open MeasureTheory Real Module
noncomputable section
namespace AHT.Net
variable {E Ω H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem union_bound (G : Ω → H → E) {t b : ℝ} (hb : 0 ≤ b)
    (tail : ∀ v : E, ‖v‖ = 1 →
      μ.real {x | ∃ h, b < |inner ℝ v (G x h)|} ≤ exp (-(t + finrank ℝ E * log 5))) :
    μ.real {x | ∃ h, 2 * b < ‖G x h‖} ≤ exp (-t) := by
  obtain ⟨N⟩ := exists_halfNet (E := E)
  let bad (v : E) := {x | ∃ h, b < |inner ℝ v (G x h)|}
  have hsub : {x | ∃ h, 2*b < ‖G x h‖} ⊆ ⋃ v ∈ N.points, bad v := by
    rintro x ⟨h, hx⟩
    by_contra hn
    apply hx.not_ge (N.norm_le hb ?_)
    intro v hv
    by_contra! hf
    exact hn (Set.mem_biUnion hv (show x ∈ bad v from ⟨h, hf⟩))
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le N.points bad).trans
  apply (Finset.sum_le_sum fun v hv => tail v (N.unit v hv)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (N.points.card : ℝ) ≤ (5 : ℝ) ^ finrank ℝ E := by exact_mod_cast N.card
  apply (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans
  rw [neg_add_rev, exp_add, exp_neg ((finrank ℝ E : ℝ) * log 5), exp_nat_mul,
    exp_log (by norm_num), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

def fluctuation (n L t : ℝ) := √(t / n) + √L * t / n

theorem shifted {n L t : ℝ} (hn : 0 < n) (hl : 0 ≤ L) (ht : 0 ≤ t) :
    fluctuation n L (t + L * log 5) ≤ 5 * fluctuation n L (L + t) := by
  have ha : t + L * log 5 ≤ 5 * (L + t) := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (show (0:ℝ) ≤ 5 by norm_num)) hl]
  unfold fluctuation
  rw [mul_add (5 : ℝ)]
  apply add_le_add
  · calc
      _ ≤ √(25 * ((L + t) / n)) := by
        apply sqrt_le_sqrt
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hn.le
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left ha (sqrt_nonneg L)]) hn.le

/-- A directional mean term R independent of t remains outside the
dimension inflation. When p_R > d_R the extra sqrt(log(2L)/n) term can
be charged to the leading square root. -/
theorem vector_tail (G : Ω → H → E) {t n C R : ℝ}
    (ht : 1 ≤ t) (hn : 0 < n) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (tail : ∀ s ≥ 1, ∀ v : E, ‖v‖ = 1 →
      μ.real {x | ∃ h, C * (fluctuation n (finrank ℝ E) s + R) <
        |inner ℝ v (G x h)|} ≤ exp (-s)) :
    μ.real {x | ∃ h, 10*C * (fluctuation n (finrank ℝ E) (finrank ℝ E + t) + R)
      < ‖G x h‖} ≤ exp (-t) := by
  let L := (finrank ℝ E : ℝ)
  have hl : 0 ≤ L := Nat.cast_nonneg _
  have hs : 1 ≤ t + L * log 5 := ht.trans (le_add_of_nonneg_right
    (mul_nonneg hl (log_nonneg (by norm_num))))
  have hs' := zero_le_one.trans hs
  have hu := union_bound μ G (t := t) (b := C * (fluctuation n L (t + L * log 5) + R))
    (by unfold fluctuation; positivity) (tail _ hs)
  apply le_trans _ hu
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro x ⟨h, hx⟩
  refine ⟨h, lt_of_le_of_lt ?_ hx⟩
  have haux := shifted hn hl (zero_le_one.trans ht)
  change 2 * (C * (fluctuation n L (t + L * log 5) + R)) ≤
    10*C * (fluctuation n L (L + t) + R)
  nlinarith [mul_le_mul_of_nonneg_left haux hc]

end AHT.Net
