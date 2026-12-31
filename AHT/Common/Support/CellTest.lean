import AHT.Common.Support.OnCells
import AHT.Common.Support.Localize

/-! Testing the global transport on one source node and its paired
instrument node, keeping the paired tree fixed for both directions. -/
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
    (O : BRS.Order κ d) (P : BRS.Order θ w)
    {t : PermTree ι} {b c : ℝ} {n l s : ℕ}

theorem test_forward (hb : 0 < b) (hc : c ∈ Ioo (0:ℝ) 1) (H : Blocks e hu g hv O P t b c n l s)
    (p r : Fin l → ι) (hp : partner t (List.ofFn p) = List.ofFn r)
    (x : CubeL2 d) (hx : x ∈ (brs O).upper n) :
    b * ‖part e hu (List.ofFn p) (smooth d u c x)‖ ≤
      ‖part g hv (List.ofFn r) (((brs P).lower (10*n)).starProjection
        (transport (pairing e hu g hv t) u c x))‖ := by
  obtain ⟨a,ha,z,hz,hk,he⟩ := part_source e hu g hv hc t (List.ofFn p)
    _ _ _ x (part_free e hu O p H.left_free hx)
  obtain ⟨y,hy,hr,h⟩ := H.forward (List.ofFn p) a ha z hz
  rw [hp] at he
  rw [← he] at h
  exact (mul_le_mul_of_nonneg_left hk hb.le).trans
    (part_bound g hv P r H.right_pos H.right_test _ hy hr h)

theorem test_backward (hb : 0 < b) (hc : c ∈ Ioo (0:ℝ) 1) (H : Blocks e hu g hv O P t b c n l s)
    (p r : Fin l → ι) (hp : partner t (List.ofFn p) = List.ofFn r)
    (y : CubeL2 w) (hy : y ∈ (brs P).upper (retained n)) :
    b * ‖part e hu (List.ofFn p)
        (ContinuousLinearMap.adjoint (transport (pairing e hu g hv t) u c) y)‖ ≤
      ‖part e hu (List.ofFn p) (((brs O).lower n).starProjection
        (ContinuousLinearMap.adjoint (transport (pairing e hu g hv t) u c) y))‖ := by
  have h := part_free g hv P r H.right_free hy
  rw [← hp] at h
  obtain ⟨a,ha,z,hz,hk,he⟩ := part_target e hu g hv hc t (List.ofFn p) _ _ _ y h
  obtain ⟨x,hx,hr,h⟩ := H.backward (List.ofFn p) a ha z hz
  rw [real_inner_comm,← ContinuousLinearMap.adjoint_inner_left,← he] at h
  exact (mul_le_mul_of_nonneg_left hk hb.le).trans
    (part_bound e hu O p H.left_pos H.left_test _ hx hr h)

end AHT.Common.Support
