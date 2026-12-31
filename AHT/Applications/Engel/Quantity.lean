import AHT.Applications.Engel.Quadratic

/-! Quantity monotonicity, with one-sided derivatives at the two endpoints
of a nondegenerate expenditure range. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel
open Real
variable {h g : ℝ → ℝ} {p a b x : ℝ}

def quantity (p : ℝ) (h : ℝ → ℝ) (x : ℝ) := x*h (log x)/p

theorem quantity_deriv (p : ℝ) (hx : 0 < x) (hh : HasDerivAt h (g (log x)) (log x)) :
    HasDerivAt (quantity p h) ((h (log x) + g (log x))/p) x := by
  convert ((hasDerivAt_id' x).mul (hh.comp x (Real.hasDerivAt_log hx.ne'))).div_const p using 1
  simp [mul_comm (g _),hx.ne']

theorem monotone_iff (hp : 0 < p) (ha : 0 < a) (hab : a < b)
    (hh : ∀ y ∈ Icc a b, HasDerivAt h (g (log y)) (log y)) :
    MonotoneOn (quantity p h) (Icc a b) ↔
      ∀ y ∈ Icc a b, 0 ≤ h (log y) + g (log y) := by
  have hd := fun y (hy : y ∈ Icc a b) => quantity_deriv p (ha.trans_le hy.1) (hh y hy)
  constructor
  · intro hm y hy
    have hl := hm.derivWithin_nonneg (x := y)
    rw [(hd y hy).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab y hy)] at hl
    rwa [le_div_iff₀ hp,zero_mul] at hl
  · intro h'
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y (interior_subset hy)).deriv]
      exact div_nonneg (h' y (interior_subset hy)) hp.le

theorem two_good_monotone {q : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hab : a < b)
    (hh : ∀ y ∈ Icc a b, HasDerivAt h (g (log y)) (log y)) :
    MonotoneOn (quantity p h) (Icc a b) ∧
      MonotoneOn (quantity q (fun t => 1 - h t)) (Icc a b) ↔
      ∀ y ∈ Icc a b, h (log y) + g (log y) ∈ Icc 0 1 := by
  have hc : ∀ y ∈ Icc a b, HasDerivAt (fun t => 1 - h t) (-g (log y)) (log y) :=
    fun y hy => (hh y hy).const_sub 1
  rw [monotone_iff hp ha hab hh,monotone_iff (g := fun t => -g t) hq ha hab hc]
  constructor
  · rintro ⟨h₁,h₂⟩ y hy
    exact ⟨h₁ y hy,by linarith only [h₂ y hy]⟩
  · intro h
    exact ⟨fun y hy => (h y hy).1,fun y hy => by linarith only [(h y hy).2]⟩

theorem piece_rule (a b c x : ℝ) : quadratic a b c x + (b+2*c*x) =
    quadratic (a+b) (b+2*c) c x := by unfold quadratic; ring

end AHT.Applications.Engel
