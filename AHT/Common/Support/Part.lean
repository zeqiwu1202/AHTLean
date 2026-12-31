import AHT.Common.Pairing.FlatCell
import AHT.Common.Pairing.Mixed
import AHT.Common.Kernel.Transition

/-! Restrict L² elements to a node of the tree, rescaling the node to
the unit cube. The local norm uses normalized volume. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {ι : Type} {d q : ℕ} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)

include hq in
theorem rescale_mem (i : ι) {f : Point d → ℝ} (hf : MemLp f 2 (uniformCube d)) :
    MemLp (f ∘ rescale (e i)) 2 (uniformCube d) := by
  have he := box_cancel hq (e i)
  have hn : (Box.unit d).jacobian (Grid.box hq (e i)) ≠ ⊤ := by
    intro hh
    rw [hh,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by finiteness))] at he
    exact ENNReal.one_ne_top he.symm
  refine MemLp.comp_measurePreserving ?_ (box_transport hq (e i))
  exact (hf.mono_measure (Measure.restrict_mono (box_sub hq _) le_rfl)).smul_measure hn

include hq in
theorem part_mem (p : List ι) (f : CubeL2 d) :
    MemLp (f ∘ inCell e p) 2 (uniformCube d) := by
  induction p using List.reverseRecOn with
  | nil => exact Lp.memLp f
  | append_singleton p i ih =>
    rw [inCell_append]
    exact rescale_mem e hq i ih

def part (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q) (p : List ι) :
    CubeL2 d →ₗ[ℝ] CubeL2 d where
  toFun f := (part_mem e hq p f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (part_mem e hq p (f+g)).coeFn_toLp.trans ?_
    refine ((inCell_preserves_null e hq p).ae_eq (Lp.coeFn_add f g)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact ((part_mem e hq p f).coeFn_toLp.add (part_mem e hq p g).coeFn_toLp).symm
  map_smul' c f := by
    apply Lp.ext
    refine (part_mem e hq p (c • f)).coeFn_toLp.trans ?_
    refine ((inCell_preserves_null e hq p).ae_eq (Lp.coeFn_smul c f)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(part_mem e hq p f).coeFn_toLp] with x hx
    exact congrArg (c • ·) hx.symm

theorem part_ae (p : List ι) (f : CubeL2 d) :
    ⇑(part e hq p f) =ᵐ[uniformCube d] f ∘ inCell e p := (part_mem e hq p f).coeFn_toLp

theorem part_nil (f : CubeL2 d) : part e hq [] f = f := Lp.ext (part_ae e hq _ f)

theorem part_append (p r : List ι) (f : CubeL2 d) :
    part e hq (p ++ r) f = part e hq r (part e hq p f) := by
  apply Lp.ext
  refine (part_ae e hq (p++r) f).trans ?_
  rw [inCell_append]
  exact ((part_ae e hq r _).trans
    ((inCell_preserves_null e hq r).ae_eq (part_ae e hq p _))).symm

end AHT.Common.Support
