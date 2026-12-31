import AHT.Examples.Weak.Second

/-! Pure and mixed coordinate curvature restrictions at p ≥ 2. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open scoped ENNReal
noncomputable section
namespace AHT.Examples.Shape
open FourierSpace

variable {m : ℕ} {X : Set (ProductPoint m 0)} {p : ℝ} {hp : (m:ℝ) < 2*p}

theorem spatial_second (hp' : 2 ≤ p) (e : Domain.Sobolev X hp) (i j : Fin m) :
    ∃ a b : Lp ℝ 2 (volume : Measure (ProductPoint m 0)),
      Weak volume (interior X) (dir j) (Domain.observation X hp e) a ∧
      Weak volume (interior X) (dir i) a b := by
  let L := (Domain.linear m 0).toContinuousLinearMap
  have hL : MeasurePreserving L volume volume := flatten_volume _ _
  have hu (k : Fin m) : L (dir k) = coordinates m (basis k) :=
    (Domain.flat_zero (dir k)).trans (Weak.axis_coordinates k)
  obtain ⟨a,b,ha,hb⟩ := Weak.h2 hp hp' e.val j i hL (hu j) (hu i)
  refine ⟨a,b,(ha.mono (Set.subset_univ _)).congr ?_ .rfl,hb.mono (Set.subset_univ _)⟩
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  exact (Set.indicator_of_mem (interior_subset hx) (value hp e.val ∘ flatten m 0)).symm

def curvature (hp' : 2 ≤ p) (e : Domain.Sobolev X hp) (i j : Fin m) :=
  (spatial_second hp' e i j).choose_spec.choose

theorem second_iff (hp' : 2 ≤ p) (e : Domain.Sobolev X hp) (i j : Fin m) :
    Valid volume (interior X) (dir j) (dir i) (Domain.observation X hp e) .second ↔
    ∀ᵐ x ∂volume.restrict (interior X), 0 ≤ curvature hp' e i j x := by
  obtain ⟨ha,hb⟩ := (spatial_second hp' e i j).choose_spec.choose_spec
  constructor
  · rintro ⟨a,b,ha',hb',h⟩
    have he := Weak.unique isOpen_interior ha' ha
    have hf := Weak.unique isOpen_interior (hb'.congr he .rfl) hb
    filter_upwards [h,hf] with x hx hz
    exact hx.trans_eq hz
  exact fun h => ⟨_,_,ha,hb,h⟩

theorem convexity_iff (hp' : 2 ≤ p) (e : Domain.Sobolev X hp) (i : Fin m) :
    restriction X (Domain.observation X hp e) (.convexity i) ↔
    ∀ᵐ x ∂volume.restrict (interior X), 0 ≤ curvature hp' e i i x :=
  second_iff hp' e i i

theorem supermodularity_iff (hp' : 2 ≤ p) (e : Domain.Sobolev X hp) :
    restriction X (Domain.observation X hp e) .supermodularity ↔
    ∀ i j : Fin m, i < j → ∀ᵐ x ∂volume.restrict (interior X), 0 ≤ curvature hp' e i j x :=
  ⟨fun h i j hij => (second_iff hp' e i j).mp (h i j hij),
   fun h i j hij => (second_iff hp' e i j).mpr (h i j hij)⟩

end AHT.Examples.Shape
