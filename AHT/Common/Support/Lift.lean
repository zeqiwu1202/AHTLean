import AHT.Common.Support.Part
import AHT.Common.Pairing.LocalProjection

/-! Transport and its adjoint on paired subtrees. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open AHT.Common.Pairing.Tree AHT.Common.Kernel
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {ι : Type} {d w κ θ u v : ℕ}
    (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)
    (g : ι ≃ (Fin w → Fin (2^v))) (hv : 1 < 2^v)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]
variable {c : ℝ}

theorem part_lift_back (t : PermTree ι) (p : List ι) (y : CubeL2 w) :
    part e hu p (lift (pairing e hu g hv t).symm y) =
      lift (pairing e hu g hv (atPath t p)).symm (part g hv (partner t p) y) := by
  apply Lp.ext
  let F := pairing e hu g hv t
  let G := pairing e hu g hv (atPath t p)
  filter_upwards [part_ae e hu p (lift F.symm y),
    (inCell_preserves_null e hu p).ae_eq (lift_ae F.symm y),
    lift_ae G.symm (part g hv (partner t p) y),
    G.forward.quasiMeasurePreserving.ae_eq (part_ae g hv (partner t p) y),ae_open d]
    with x hx hy hz hw h
  exact (hx.trans hy).trans ((congrArg y (pairing_inCell e hu g hv t p h)).trans
    (hz.trans hw).symm)

theorem part_lift (t : PermTree ι) (p : List ι) (x : CubeL2 d) :
    part g hv (partner t p) (lift (pairing e hu g hv t) x) =
      lift (pairing e hu g hv (atPath t p)) (part e hu p x) := by
  have h := part_lift_back e hu g hv t p (lift (pairing e hu g hv t) x)
  have he : lift (pairing e hu g hv t).symm (lift (pairing e hu g hv t) x) = x :=
    lift_back (pairing e hu g hv t).symm x
  rw [he] at h
  rw [h,lift_back]

theorem lift_const (F : Iso (uniformCube d) (uniformCube w)) {x : CubeL2 d} {a : ℝ}
    (h : ∀ᵐ z ∂uniformCube d, x z = a) : ∀ᵐ z ∂uniformCube w, lift F x z = a := by
  filter_upwards [lift_ae F x,F.backward.quasiMeasurePreserving.ae h] with z hz h
  exact hz.trans h

theorem smooth_one (x : CubeL2 d) (u : ℕ) : smooth d u 1 x = x := by
  simp [smooth]

theorem smooth_apply (x : CubeL2 d) (u : ℕ) (c : ℝ) :
    smooth d u c x = c • x + (1-c) • (averages d u).starProjection x := rfl

theorem smooth_contract (hc : c ∈ Ioo (0:ℝ) 1) (u : ℕ) (x : CubeL2 d) :
    ‖smooth d u c x‖ ≤ ‖x‖ :=
  ((smooth d u c).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _)
    (smooth_norm _ _ (Ioo_subset_Icc_self hc)))

theorem smooth_lower (hc : c ∈ Ioo (0:ℝ) 1) (u : ℕ) (x : CubeL2 d) :
    c * ‖x‖ ≤ ‖smooth d u c x‖ :=
  averaging_lower (averages d u) hc.2.le x

theorem transport_apply (F : Iso (uniformCube d) (uniformCube w)) (u : ℕ) (c : ℝ)
    (x : CubeL2 d) : transport F u c x = lift F (smooth d u c x) := rfl

theorem transport_adj (F : Iso (uniformCube d) (uniformCube w)) (u : ℕ) (c : ℝ)
    (y : CubeL2 w) : ContinuousLinearMap.adjoint (transport F u c) y =
      smooth d u c (lift F.symm y) := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm,transport_apply,lift_inner,
    ← real_inner_comm (smooth _ _ _ x),smooth_apply,smooth_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,Submodule.inner_starProjection_left_eq_right]

end AHT.Common.Support
