import AHT.Common.Support.Chart
import AHT.LowerBound.StructuralDomain

/-! Instrument and structural specializations of the support maps.
Both instrument profiles are placed inside one affine region, fixed over
all subsequent dyadic resolutions. -/
noncomputable section
open MeasureTheory Set Filter Function AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support
variable {d m n : ℕ} {W : Set (Point d)} {X : Set (ProductPoint m n)}

abbrev idPoint (d : ℕ) := MeasurableEquiv.refl (Point d)

structure Located (Y : Window W) (R : Box d) : Prop where
  first : cell Y.a Y.s ⊆ R.region
  second : cell Y.b Y.s ⊆ R.region

theorem window_in (hd : 0 < d) (R : Box d) (h : R.region ⊆ W) :
    ∃ Y : Window W, Located Y R := by
  obtain ⟨T⟩ := window_exists hd (U := R.region)
    (by rw [R.opened.interior_eq]; exact R.nonempty)
  exact ⟨⟨T.i,T.a,T.b,T.s,T.pos,T.local_sub.trans h,T.aux_sub.trans h,T.apart⟩,
    T.local_sub,T.aux_sub⟩

theorem strict_volume {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B E : Set α} (ha : A ⊆ E) (hb : B ⊆ E) (hd : Disjoint A B)
    (hm : MeasurableSet B) (hp : 0 < μ B) (hf : μ A ≠ ⊤) : μ A < μ E := by
  have h := measure_mono (μ := μ) (union_subset ha hb)
  rw [measure_union hd hm] at h
  exact (ENNReal.lt_add_right hf hp.ne').trans_le h

def cubeAt (a : Point d) {s : ℝ} (hs : 0 < s) : Box d :=
  ⟨a,fun i => a i+s,fun _ => lt_add_of_pos_right _ hs⟩

theorem choose_region (hd : 0 < d) (hi : (interior W).Nonempty) :
    ∃ R : Box d, R.region ⊆ W ∧ volume R.region < volume W := by
  obtain ⟨T⟩ := window_exists hd hi
  let R := cubeAt T.a T.pos
  let S := cubeAt T.b T.pos
  exact ⟨R,T.local_sub,strict_volume T.local_sub T.aux_sub T.apart
    S.opened.measurableSet S.measure_pos R.measure_lt.ne⟩

theorem instruments (hd : 0 < d) (hW : 0 < volume.real W)
    (hi : (interior W).Nonempty) :
    ∃ (Y : Window W) (R S : Box d), Located Y R ∧ R.region ⊆ W ∧
      Icc S.a S.b ⊆ (Box.unit d).region ∧ Nonempty (Chart W (idPoint d) R S) := by
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨R,hr,ht⟩ := choose_region hd hi
  obtain ⟨Y,hY⟩ := window_in hd R hr
  obtain ⟨S,_,hs,_,hc⟩ := Chart.general hd (P := idPoint d)
    (MeasurePreserving.id volume) hW hr ht
  exact ⟨Y,R,S,hY,hr,hs,hc⟩

theorem structural (D : StructuralDomain X) (R : Box (m+n))
    (hr : flatten m n ⁻¹' R.region ⊆ X) (ht : volume R.region < volume X) :
    ∃ S : Box (m+n), Icc S.a S.b ⊆ (Box.unit (m+n)).region ∧
      Nonempty (Chart X (flatten m n) R S) := by
  haveI : Nonempty (Fin m) := ⟨⟨0,D.dimension⟩⟩
  haveI : Nonempty (Fin (m+n)) := ⟨⟨0,Nat.add_pos_left D.dimension n⟩⟩
  haveI : NoAtoms (volume : Measure (ProductPoint m n)) := by
    constructor
    intro x
    have he := (flatten_volume m n).measure_preimage
      (measurableSet_singleton (flatten m n x)).nullMeasurableSet
    have hx : flatten m n ⁻¹' {flatten m n x} = {x} := Set.ext fun _ => (flatten m n).injective.eq_iff
    rw [hx,measure_singleton (flatten m n x)] at he
    exact he
  obtain ⟨S,_,hs,_,hc⟩ := Chart.general (Nat.add_pos_left D.dimension n)
    (flatten_volume m n) D.positive hr ht
  exact ⟨S,hs,hc⟩

end AHT.Common.Support
