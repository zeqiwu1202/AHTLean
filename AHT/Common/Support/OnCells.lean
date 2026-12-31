import AHT.Common.Support.Lift
import AHT.Common.Support.Origin
import AHT.Common.Support.Blocks

/-! The averaged transfer from each cell is the local transfer at c
on the origin path and at 1 elsewhere. The input in the latter case
remains in the free space because the added term is constant. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open AHT.Common.Pairing.Tree AHT.Common.Kernel
open scoped RealInnerProductSpace
namespace AHT.Common.Support

open BRS Spline
variable {ι : Type} {d w κ θ u v : ℕ}
    (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)
    (g : ι ≃ (Fin w → Fin (2^v))) (hv : 1 < 2^v)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]
    [NeZero d] [NeZero κ] [NeZero θ]
    {c : ℝ}

theorem part_source (hc : c ∈ Ioo (0:ℝ) 1) (t : PermTree ι) (p : List ι)
    (q j L : ℕ) (x : CubeL2 d)
    (hx : part e hu p x ∈ Walsh.space κ L (free κ d q j)) :
    ∃ a ∈ ({1,c} : Set ℝ), ∃ z ∈ Walsh.space κ L (free κ d q j),
      ‖part e hu p (smooth d u c x)‖ ≤ ‖z‖ ∧
      part g hv (partner t p) (transport (pairing e hu g hv t) u c x) =
        transport (pairing e hu g hv (atPath t p)) u a z := by
  rw [transport_apply,part_lift]
  rcases part_alternative e hu p x with he | ⟨a,ha⟩
  · refine ⟨c,by simp,part e hu p x,hx,?_,?_⟩
    · rw [smooth_apply,map_add,map_smul,map_smul,he]
      exact smooth_contract hc _ _
    · rw [transport_apply,smooth_apply,smooth_apply,map_add,map_smul,map_smul,he]
  · refine ⟨1,by simp,part e hu p (smooth d u c x),?_,le_rfl,?_⟩
    · rw [smooth_apply,map_add,map_smul,map_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
        (Submodule.smul_mem _ _ (Walsh.constant_mem L _ a ha))
    · rw [transport_apply,smooth_one]

theorem part_target (hc : c ∈ Ioo (0:ℝ) 1) (t : PermTree ι) (p : List ι)
    (q j L : ℕ) (y : CubeL2 w)
    (hy : part g hv (partner t p) y ∈ Walsh.space θ L (free θ w q j)) :
    ∃ a ∈ ({1,c} : Set ℝ), ∃ z ∈ Walsh.space θ L (free θ w q j),
      ‖part e hu p (ContinuousLinearMap.adjoint (transport (pairing e hu g hv t) u c) y)‖ ≤ ‖z‖ ∧
      part e hu p (ContinuousLinearMap.adjoint (transport (pairing e hu g hv t) u c) y) =
        ContinuousLinearMap.adjoint (transport (pairing e hu g hv (atPath t p)) u a) z := by
  let F := pairing e hu g hv t
  let G := pairing e hu g hv (atPath t p)
  let Y := part g hv (partner t p) y
  rw [transport_adj]
  rcases part_alternative e hu p (lift F.symm y) with he | ⟨a,ha⟩
  · have h : part e hu p (smooth d u c (lift F.symm y)) = smooth d u c (lift G.symm Y) := by
      rw [smooth_apply,map_add,map_smul,map_smul,he,part_lift_back]
      rfl
    refine ⟨c,by simp,Y,hy,?_,?_⟩
    · rw [h]
      exact (smooth_contract hc _ _).trans_eq ((lift G.symm).norm_map Y)
    · rw [h,transport_adj]
  · let Z := part e hu p (smooth d u c (lift F.symm y))
    refine ⟨1,by simp,lift G Z,?_,((lift G).norm_map Z).symm.le,?_⟩
    · unfold Z
      rw [smooth_apply,map_add,map_smul,map_smul,part_lift_back,map_add,map_smul,map_smul,
        lift_back]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy)
        (Submodule.smul_mem _ _ (Walsh.constant_mem L _ a (lift_const G ha)))
    · rw [transport_adj,smooth_one]
      exact (lift_back G.symm Z).symm

end AHT.Common.Support
