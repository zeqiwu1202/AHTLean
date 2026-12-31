import AHT.Examples.TestFunctions

/-! # A smooth normalized direction for each of the linear shape restrictions -/

open MeasureTheory
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Shape
open Slutsky

inductive Order where
  | value
  | slope
  | second

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u w : V}
  {ψ φ : V → ℝ} {D : Set V}

def test (u w : V) (ψ : V → ℝ) : Order → V → ℝ
  | .value => -ψ
  | .slope => derivative ψ u
  | .second => -derivative (derivative ψ w) u

theorem derivative_smooth (h : ContDiff ℝ ∞ ψ) (u : V) :
    ContDiff ℝ ∞ (derivative ψ u) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem regular_test (u w : V) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ D)
    (hd : ContDiff ℝ ∞ ψ) (k : Order) :
    ContDiff ℝ ∞ (test u w ψ k) ∧ HasCompactSupport (test u w ψ k) ∧
      tsupport (test u w ψ k) ⊆ D := by
  cases k with
  | value =>
    rw [test, tsupport_neg]
    exact ⟨hd.neg,hc.neg,hs⟩
  | slope =>
    exact ⟨derivative_smooth hd u,hc.fderiv_apply ℝ u,(tsupport_fderiv_apply_subset ℝ u).trans hs⟩
  | second =>
    rw [test,tsupport_neg]
    exact ⟨(derivative_smooth (derivative_smooth hd w) u).neg,
      ((hc.fderiv_apply ℝ w).fderiv_apply ℝ u).neg,
      (tsupport_fderiv_apply_subset ℝ u).trans ((tsupport_fderiv_apply_subset ℝ w).trans hs)⟩

variable [MeasurableSpace V] {μ : Measure V}

/-- For the second derivatives use u = w for convexity, and u, w
the first two coordinate directions for supermodularity. -/
def Valid (μ : Measure V) (D : Set V) (u w : V) (φ : V → ℝ) : Order → Prop
  | .value => ∀ᵐ x ∂μ.restrict D, 0 ≤ φ x
  | .slope => ∃ a, Weak μ D u φ a ∧ ∀ᵐ x ∂μ.restrict D, 0 ≤ a x
  | .second => ∃ a b, Weak μ D u φ a ∧ Weak μ D w a b ∧ ∀ᵐ x ∂μ.restrict D, 0 ≤ b x

theorem valid_sign (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ D)
    (hd : ContDiff ℝ 2 ψ) (hn : ∀ x, 0 ≤ ψ x) (k : Order) (h : Valid μ D u w φ k) :
    (∫ x in D, φ x * test u w ψ k x ∂μ) ≤ 0 := by
  cases k with
  | value => exact nonnegative hn h
  | slope =>
    obtain ⟨a,ha,h⟩ := h
    exact monotone hn (hd.of_le (by norm_num)) hc hs ha h
  | second =>
    obtain ⟨a,b,ha,hb,h⟩ := h
    exact second hn hd hc hs ha hb h

variable [BorelSpace V] [FiniteDimensional ℝ V]

theorem direction (μ : Measure V) [μ.IsAddHaarMeasure] (ho : IsOpen D) (hne : D.Nonempty)
    {l : V →L[ℝ] ℝ} (hu : l u = 1) (hw : l w = 1) (k : Order) :
    ∃ v : V → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ D ∧
      (∫ x in D, |v x| ∂μ) = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ {φ h : V → ℝ},
        Integrable φ (μ.restrict D) → Valid μ D u w φ k → (∀ᵐ x ∂μ.restrict D, h x = 0) →
        ∀ δ : ℝ, c * δ ≤ distance (μ.restrict D) φ h v δ := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hs,hc,hd,hr,hv⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
  have hn (y : V) : 0 ≤ f y := (hr (Set.mem_range_self y)).1
  have hd2 : ContDiff ℝ 2 f :=
    hd.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hz : ∃ y, f y ≠ 0 := ⟨x,hv.trans_ne one_ne_zero⟩
  have hnz : ∃ y, test u w f k y ≠ 0 := by
    cases k with
    | value => exact ⟨x,neg_ne_zero.mpr (hv.trans_ne one_ne_zero)⟩
    | slope => exact (derivatives_nonzero μ l hu hu hc hd2 hn hz).1
    | second => exact (derivatives_nonzero μ l hu hw hc hd2 hn hz).2
  obtain ⟨hd',hc',hs'⟩ := regular_test u w hc hs hd k
  obtain ⟨h1,c,hc0,hsep⟩ := certificate (μ := μ) hd'.continuous hc' hs' hnz
  let N := ∫ y in D, |test u w f k y| ∂μ
  have he : (fun y => test u w f k y / N) = fun y => test u w f k y * N⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  have hh : tsupport (fun y => test u w f k y / N) ⊆ D := by
    rw [he]
    exact tsupport_mul_subset_left.trans hs'
  refine ⟨_,hd'.div_const N,hc'.comp_left (g := fun t => t / N) (by simp),hh,h1,
    c,hc0,?_⟩
  intro φ h hi hφ hh
  exact hsep hi (valid_sign hc hs hd2 hn k hφ) hh

end AHT.Examples.Shape
