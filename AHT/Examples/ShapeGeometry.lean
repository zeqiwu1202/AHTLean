import AHT.Examples.ShapeClass

/-! Separation on the structural domain for the weak shape restrictions. -/

open MeasureTheory Real AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Shape
open Bump Box

variable {m : ℕ} {X : Set (ProductPoint m 0)} {k : Rule m}
    {D : StructuralDomain X} {φ : ProductPoint m 0 → ℝ}
    {B τ p R : ℝ} {K : Classes (Candidates (ProductPoint m 0) B)}

theorem valid_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] {μ : Measure V} {S T : Set V} {u w : V} {f : V → ℝ} {k : Order}
    (hs : S ⊆ T) (hv : Valid μ T u w f k) : Valid μ S u w f k := by
  have h := ae_mono (Measure.restrict_mono (μ := μ) hs le_rfl)
  cases k with
  | value => exact Filter.Eventually.filter_mono h hv
  | slope =>
    obtain ⟨a,ha,hn⟩ := hv
    exact ⟨a,Weak.mono ha hs,hn.filter_mono h⟩
  | second =>
    obtain ⟨a,b,ha,hb,hn⟩ := hv
    exact ⟨a,b,Weak.mono ha hs,Weak.mono hb hs,hn.filter_mono h⟩

def sumCoord (m : ℕ) : ProductPoint m 0 →L[ℝ] ℝ :=
  (total m).comp (ContinuousLinearMap.fst ℝ _ _)

theorem unit (i : Fin m) : sumCoord m (dir i) = 1 := total_axis i

theorem separates (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B)
    (h₀ : Candidates (ProductPoint m 0) B) (hne : D.G.Nonempty)
    (hz : ∀ x ∈ D.G, h₀.val x = 0) (had : admissible k)
    (hr : ∀ ψ ∈ K.restricted, restriction X ψ.val k)
    (he : ∀ ψ ∈ K.restricted, ∃ (f : ProductPoint m 0 → ℝ) (M : ℝ),
      Set.EqOn ψ.val f X ∧ Continuous f ∧ ∀ x, |f x| ≤ M) :
    ∃ (c : ℝ) (H : Baseline D.partialRectangle B τ), H.h = h₀ ∧
      ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧ tsupport H.v ⊆ D.G ∧
      LowerBound.Geometry H K c 1 := by
  have h := Domain.uniform D
  have hi := interior_maximal D.geo D.openG
  cases k with
  | nonnegativity =>
    let i : Fin m := ⟨0,D.dimension⟩
    apply Geometry.linear h hτ hB h₀ K D.openG hne (unit i) (unit i) .value hz
    intro ψ hψ
    exact (ae_restrict_mem D.openG.measurableSet).mono fun x hx => hr ψ hψ x (D.geo hx)
  | monotonicity i =>
    exact Geometry.linear h hτ hB h₀ K D.openG hne (unit i) (unit i) .slope hz
      (fun ψ hψ => valid_mono hi (hr ψ hψ))
  | convexity i =>
    exact Geometry.linear h hτ hB h₀ K D.openG hne (unit i) (unit i) .second hz
      (fun ψ hψ => valid_mono hi (hr ψ hψ))
  | supermodularity =>
    obtain ⟨i,j,hij⟩ := had
    exact Geometry.linear h hτ hB h₀ K D.openG hne (unit j) (unit i) .second hz
      (fun ψ hψ => valid_mono hi (hr ψ hψ i j hij))
  | slutsky i j =>
    have hij : i ≠ j := had
    have he' : price i j (dir i) = -1 := by simp [price,dir,diffCoord,axis,hij.symm]
    apply Geometry.slutsky h hτ hB h₀ K D.openG hne he' (dir j) hz
    intro ψ hψ
    obtain ⟨a,b,ha,hb,hb',hi'⟩ := hr ψ hψ
    obtain ⟨f,M,hf,hc,hm⟩ := he ψ hψ
    exact ⟨a,b,ha.mono hi,Weak.chain_eqOn D.openG (hf.mono D.geo) hc hm
      (hb'.mono_set D.geo) (hb.mono hi),
      hi'.filter_mono (ae_mono (Measure.restrict_mono D.geo le_rfl))⟩

end AHT.Examples.Shape
