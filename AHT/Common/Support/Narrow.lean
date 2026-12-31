import AHT.Common.Support.Windows

/-! Choose one smaller structural rectangle that accommodates both the
partial and the full-dimensional tilings. -/
noncomputable section
open MeasureTheory Set AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support

variable {m n : ℕ} {X : Set (ProductPoint m n)} (R : Box (m+n))

def firstBox : Box m :=
  ⟨fun i => R.a (Fin.castAdd n i),fun i => R.b (Fin.castAdd n i),fun _ => R.lt _⟩

def secondBox : Box n :=
  ⟨fun i => R.a (Fin.natAdd m i),fun i => R.b (Fin.natAdd m i),fun _ => R.lt _⟩

theorem flatten_left (x : ProductPoint m n) (i : Fin m) :
    flatten m n x (i.castAdd n) = x.1 i := by
  rw [← finSumFinEquiv_apply_left]
  exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) finSumFinEquiv
    ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm x) (Sum.inl i)

theorem flatten_right (x : ProductPoint m n) (i : Fin n) :
    flatten m n x (i.natAdd m) = x.2 i := by
  rw [← finSumFinEquiv_apply_right]
  exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) finSumFinEquiv
    ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm x) (Sum.inr i)

theorem blocks : flatten m n ⁻¹' R.region = (firstBox R).region ×ˢ (secondBox R).region := by
  ext x
  rw [Set.mem_preimage,Set.mem_prod]
  constructor
  · intro h
    constructor
    · intro i _
      have he := h (i.castAdd n) trivial
      rw [flatten_left] at he
      exact he
    intro i _
    have he := h (i.natAdd m) trivial
    rw [flatten_right] at he
    exact he
  intro h i _
  cases i using Fin.addCases with
  | left i => rw [flatten_left]; exact h.1 i trivial
  | right i => rw [flatten_right]; exact h.2 i trivial

variable (D : StructuralDomain X) (hr : R.region ⊆ rectangleImage D.U D.V)
include hr

theorem smaller : (firstBox R).region ×ˢ (secondBox R).region ⊆ D.U ×ˢ D.V := by
  rw [← blocks]
  exact fun _ hx => flatten_mem.mp (hr hx)

theorem smaller_first : (firstBox R).region ⊆ D.U := by
  obtain ⟨v,hv⟩ := (secondBox R).nonempty
  exact fun x hx => (smaller R D hr (show (x,v) ∈ _ from ⟨hx,hv⟩)).1

def narrow : StructuralDomain X where
  dimension := D.dimension
  positive := D.positive
  U := (firstBox R).region
  V := (secondBox R).region
  G := D.G
  openU := (firstBox R).opened
  openV := (secondBox R).opened
  openG := D.openG
  nonemptyU := (firstBox R).nonempty
  nonemptyV := (secondBox R).nonempty
  volumeV := ENNReal.toReal_pos (secondBox R).measure_pos.ne' (secondBox R).measure_lt.ne
  sub := (smaller R D hr).trans D.sub
  geo := D.geo
  disjoint := D.disjoint.mono_left (smaller R D hr)

omit hr

theorem select_smaller (D : StructuralDomain X) :
    ∃ R : Box (m+n), R.region ⊆ rectangleImage D.U D.V ∧ volume R.region < volume X := by
  obtain ⟨R,hr,ht⟩ := choose_region (Nat.add_pos_left D.dimension n)
    (rectangleImage_interior D.openU D.openV D.nonemptyU D.nonemptyV)
  refine ⟨R,hr,ht.trans_le ?_⟩
  rw [← (flatten_volume m n).measure_preimage
    (rectangleImage_open D.openU D.openV).measurableSet.nullMeasurableSet]
  exact measure_mono (fun _ hx => D.sub (flatten_mem.mp hx))

end AHT.Common.Support
