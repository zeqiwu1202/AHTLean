import AHT.Applications.Engel.MeanP

/-! Exact quadratic shift and the segment-wise minimum test. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel

def quadratic (a b c x : ℝ) := a + b*x + c*x^2

theorem quadratic_deriv (a b c x : ℝ) :
    HasDerivAt (quadratic a b c) (b+2*c*x) x := by
  unfold quadratic
  convert (((hasDerivAt_id' x).const_mul b).const_add a).add
    (((hasDerivAt_id' x).pow 2).const_mul c) using 1
  ring

theorem shift (a b c x h : ℝ) :
    quadratic a b c (x-h) =
      quadratic a b c x - h * (b+2*c*x) + h^2/2 * (2*c) := by
  unfold quadratic
  ring

theorem quadratic_minimum {a b c l r : ℝ} (hl : l ≤ r) :
    (∀ x ∈ Icc l r, 0 ≤ quadratic a b c x) ↔
    0 ≤ quadratic a b c l ∧ 0 ≤ quadratic a b c r ∧
    (0 < c → -b/(2*c) ∈ Ioo l r → 0 ≤ quadratic a b c (-b/(2*c))) := by
  refine ⟨fun h => ⟨h l (left_mem_Icc.mpr hl),h r (right_mem_Icc.mpr hl),
    fun _ hp => h _ (Ioo_subset_Icc_self hp)⟩,?_⟩
  rintro ⟨hl',hr',hv⟩ x ⟨h₁,h₂⟩
  rcases hl.eq_or_lt with hh|hh
  · rw [h₁.antisymm (hh ▸ h₂ : x ≤ l)] at hl'
    exact hl'
  by_cases hc : 0 < c
  · let t := -b/(2*c)
    have he (z : ℝ) : quadratic a b c z = quadratic a b c t + c * (z-t)^2 := by
      unfold quadratic t
      field_simp
      ring
    rcases le_or_gt t l with ht | ht
    · rw [he] at hl' ⊢
      exact hl'.trans (by gcongr)
    rcases le_or_gt r t with hs | hs
    · rw [he] at hr' ⊢
      rw [show (r-t)^2 = (t-r)^2 by ring] at hr'
      rw [show (x-t)^2 = (t-x)^2 by ring]
      exact hr'.trans (by gcongr)
    rw [he]
    exact add_nonneg (hv hc ⟨ht,hs⟩) (by positivity)
  · apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hh)
    have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc)
      (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h
    have hp := mul_nonneg (sub_nonneg.mpr h₂) hl'
    have hq := mul_nonneg (sub_nonneg.mpr h₁) hr'
    unfold quadratic at *
    linarith only [hp,hq,hm]

end AHT.Applications.Engel
