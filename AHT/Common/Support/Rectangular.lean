import AHT.Common.Support.Rectangle
import AHT.Common.Support.Frame

/-! Choose a single affine chart on both rectangular supports while
keeping all dyadic profiles in a smaller, separated patch. -/
noncomputable section
open MeasureTheory Set AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support

variable {m n d : ℕ} {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R : Box (m+n)} {Q : Box d}

theorem rectangular_frame (I : Instruments W) (hQ : Rectangular W (idPoint d) Q) :
    ∃ F : Frame W, F.chart.toFun = Q.change (Box.unit d) ∧
      ∀ w, w ∈ F.chart.good := by
  obtain ⟨Y,hY⟩ := window_in I.dimension Q hQ.inside
  exact ⟨⟨I,Q,Box.unit d,hQ.global (MeasurePreserving.id volume),Y,hY⟩,
    rfl,fun w => (Q.change _).symm_apply_apply w⟩

theorem rectangular_coordinates (D : StructuralDomain X) (hR : Rectangular X (flatten m n) R) :
    ∃ J : Coordinates D, J.chart.toFun = (R.change (Box.unit (m+n))) ∘ flatten m n ∧
      ∀ x, x ∈ J.chart.good := by
  obtain ⟨A,ha,_⟩ := select_smaller D
  have hs : A.region ⊆ Icc R.a R.b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := ha hy
    exact hR.outside (D.sub hx)
  let B := A.inset
  have hi : Icc B.a B.b ⊆ R.region := A.inset_inside.trans (R.open_inside A hs)
  have hb : B.region ⊆ rectangleImage D.U D.V := B.sub.trans (A.inset_inside.trans ha)
  let D' := narrow B D hb
  obtain ⟨P⟩ := window_exists D.dimension (U := D'.U)
    (by rw [D'.openU.interior_eq]; exact D'.nonemptyU)
  obtain ⟨P'⟩ := window_exists (Nat.add_pos_left D.dimension n)
    (rectangleImage_interior D'.openU D'.openV D'.nonemptyU D'.nonemptyV)
  have hle : B.a ≤ B.b := fun i => (B.lt i).le
  have hsub := R.image_inside (Box.unit (m+n)) B (hi ⟨le_rfl,hle⟩) (hi ⟨hle,le_rfl⟩)
  let J : Coordinates D := ⟨B,hb,_,hR.subchart (flatten_volume m n) B,hsub,P,P'⟩
  exact ⟨J,rfl,fun x => ((flatten m n).trans (R.change (Box.unit _))).symm_apply_apply x⟩

end AHT.Common.Support
