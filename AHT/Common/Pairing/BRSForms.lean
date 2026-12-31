import AHT.Common.Pairing.Witness
import AHT.Common.Pairing.MixedForms
import AHT.Common.Kernel.Transition

/-! # The matrices of the actual mixed transport in the two local BRS families -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open MeasureTheory AHT.Common.Support AHT.Common.Kernel AHT.Common.BRS
open AHT.LowerBound.Bump Tree Grid Matrix
open scoped RealInnerProductSpace

variable {d w κ θ u v s L : ℕ} {ι : Type}

def basis (κ L : ℕ) (U : Finset (BRS.Index d)) (i : Fin U.card) : CubeL2 d :=
  Spline.cubeRep d (column κ L (word U i))

theorem basis_ae (κ L : ℕ) (U : Finset (BRS.Index d)) (i : Fin U.card) :
    ⇑(basis κ L U i) =ᵐ[uniformCube d] columns κ L U i :=
  Spline.embed_ae _ _

theorem basis_l2 (κ L : ℕ) (U : Finset (BRS.Index d)) (i : Fin U.card) :
    (Admissible.of_continuous (columns_continuous κ L U i)).l2 = basis κ L U i :=
  Lp.ext ((Admissible.of_continuous (columns_continuous κ L U i)).coe_l2.trans
    (basis_ae κ L U i).symm)

variable (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)
    (g : ι ≃ (Fin w → Fin (2^v))) (hv : 1 < 2^v)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

def matrix (κ θ s : ℕ) (U : Finset (BRS.Index d)) (V : Finset (BRS.Index w))
    (c : ℝ) (t : PermTree ι) : Mat V.card U.card :=
  Matrix.of fun i j => ⟪transport (pairing e hu g hv t) u c (basis κ (u*s) U j),
    basis θ (v*s) V i⟫

theorem matrix_eq {U : Finset (BRS.Index d)} (θ : ℕ) (V : Finset (BRS.Index w))
    {c : ℝ} {f : Fin U.card → Point d → ℝ}
    (hf : ∀ j, ⇑(mixed u c (basis κ (u*s) U j)) =ᵐ[uniformCube d] f j) :
    matrix e hu g hv κ θ s U V c = localMatrix e hu g hv f (columns θ (v*s) V) := by
  funext t
  refine Matrix.ext fun i j => ?_
  let F := pairing e hu g hv t
  let z := basis θ (v*s) V i
  change ⟪lift F (mixed u c (basis κ (u*s) U j)),z⟫ = _
  rw [lift_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae F.symm z,F.forward.quasiMeasurePreserving.ae (basis_ae θ (v*s) V i),
    hf j] with x hx hy hz
  rw [Real.inner_apply,hx.trans hy,hz,mul_comm]

variable [NeZero κ] [NeZero θ] [NeZero d] [NeZero w]
    {U : Finset (BRS.Index d)} {V : Finset (BRS.Index w)}
    {i : ι} {c : ℝ}

theorem forward (hi : i ≠ origin e) (hc : c ≠ 0)
    (hU : ∃ q t, U = free κ d q t) (hV : ∃ q t, V = test θ w q t)
    (hX : Fits κ (u*s) U) (hW : Fits θ (v*s) V) (hm : 2 * U.card ≤ V.card) :
    LocalPair e hu g hv κ θ (picked (s := s) i) _ _ (matrix e hu g hv κ θ s U V c) := by
  obtain ⟨q,t,rfl⟩ := hU
  obtain ⟨q',t',rfl⟩ := hV
  have hn : (test θ w q' t').Nonempty := Finset.card_pos.mp
    ((Nat.mul_pos (by decide) (Finset.card_pos.mpr ⟨_,free_zero κ d q t⟩)).trans_le hm)
  obtain ⟨f,hf,he,h⟩ := mixed_forms e hu i hi hc
    (fun j => Admissible.of_continuous (columns_continuous κ (u*s) (free κ d q t) j))
  simp only [basis_l2] at he
  rw [matrix_eq e hu g hv _ _ he]
  exact LocalPair.forward hf (columns_continuous _ _ _) hm
    ((h s κ).1 (picked_free e hu i hX)) (partner_test g hv i hW hn)

omit [NeZero w] in
theorem backward (hi : i ≠ origin e) (hc : c ≠ 0)
    (hU : ∃ q t, U = test κ d q t) (hV : ∃ q t, V = free θ w q t)
    (hX : Fits κ (u*s) U) (hW : Fits θ (v*s) V) (hm : 2 * V.card ≤ U.card) :
    LocalPair e hu g hv κ θ (picked (s := s) i) _ _
      (fun t => (matrix e hu g hv κ θ s U V c t)ᵀ) := by
  obtain ⟨q,t,rfl⟩ := hU
  obtain ⟨q',t',rfl⟩ := hV
  have hn : (test κ d q t).Nonempty := Finset.card_pos.mp
    ((Nat.mul_pos (by decide) (Finset.card_pos.mpr ⟨_,free_zero θ w q' t'⟩)).trans_le hm)
  obtain ⟨f,hf,he,h⟩ := mixed_forms e hu i hi hc
    (fun j => Admissible.of_continuous (columns_continuous κ (u*s) (test κ d q t) j))
  simp only [basis_l2] at he
  rw [matrix_eq e hu g hv _ _ he]
  exact LocalPair.backward hf (columns_continuous _ _ _) hm
    ((h s κ).2 (picked_test e hu i hX hn)) (partner_free g hv i hW)

end
end AHT.Common.Pairing.Walsh
