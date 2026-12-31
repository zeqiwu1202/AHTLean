import AHT.Common.Pairing.Triangular
import AHT.Common.Pairing.MatrixSelection
import AHT.Common.Pairing.RootMean
import Mathlib.Analysis.Matrix.Normed

/-! # Proposition A.1. Choice of all permutation labels -/

namespace AHT.Common.Pairing
noncomputable section

open Matrix MeasureTheory Tree.Joint
open scoped Matrix.Norms.Elementwise

variable {ι U V K J : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype U] [Fintype V] [Fintype K] [DecidableEq K] [Fintype J]

local instance : ContinuousENorm (Matrix U V ℝ) := SeminormedAddGroup.toContinuousENorm

abbrev PermTree (ι : Type) := Tree ι (Equiv.Perm ι)

/-- The centered child-moment recursion in the rescaled coordinates. -/
def MomentEquation (Z : PermTree ι → Matrix U V ℝ)
    (x : ι → V → ℝ) (y : ι → U → ℝ)
    (X : ι → Matrix V V ℝ) (Y : ι → Matrix U U ℝ) :=
  ∀ (σ : Equiv.Perm ι) u, Z (Tree.node σ u) =
    (Fintype.card ι : ℝ)⁻¹ • ∑ i, (vecMulVec (y (σ i)) (x i) +
      Y (σ i) * Z (u i) * (X i)ᵀ)

/-- A single tree makes all local blocks uniformly bounded below at
every node. The rows and columns may depend on the local problem. -/
theorem select_permutations [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]
    [MeasurableSpace (Equiv.Perm ι)]
    (Z : PermTree ι → Matrix U V ℝ)
    (hi : Integrable Z (iidTree ι (Equiv.Perm ι)))
    (hzero : ∫ t, Z t ∂iidTree ι (Equiv.Perm ι) = 0)
    {x : ι → V → ℝ} {y : ι → U → ℝ}
    {X : ι → Matrix V V ℝ} {Y : ι → Matrix U U ℝ}
    (hx : ∑ i, x i = 0) (hy : ∑ j, y j = 0)
    (hsx : Submodule.span ℝ (Set.range x) = ⊤)
    (hsy : Submodule.span ℝ (Set.range y) = ⊤)
    (tx : Triangular X) (ty : Triangular Y) (hz : MomentEquation Z x y X Y)
    (path : K → List ι) (l : List K) (hl : l.Nodup) {s : ℕ}
    (hp : ∀ i, (path i).length = s+1)
    {rows cols : J → ℕ} (N : ∀ j : J, PermTree ι → Mat (rows j) (cols j))
    (hc : ∀ j, Continuous (N j)) (H : ∀ j, Tree.FullVariation path Z l (N j))
    (C : ∀ j, OrthoChart (N j)) :
    ∃ b : ℝ, 0 < b ∧ ∃ t, ∀ p j (v : EuclideanSpace ℝ (Fin (C j).cols)),
      b * ‖v‖ ≤ ‖((C j).change (N j (Tree.atPath t p))).toLpLin 2 2 v‖ := by
  let R : Tree.Recurrence Z :=
    { offset := offset x y
      part := childPart X Y
      onto := childPart_surjective X Y tx ty
      eqn := by
        intro σ u
        rw [hz,Finset.sum_add_distrib,smul_add,Finset.smul_sum,Finset.smul_sum]
        unfold offset
        rw [Finset.smul_sum]
        rfl }
  have hs := R.root_span hi hzero (offset_span x y (spanDiff_top_of_sum_zero x hx hsx)
      (spanDiff_top_of_sum_zero y hy hsy))
  let v : (K → Matrix U V ℝ) ≃ₗ[ℝ] ((K × U × V) → ℝ) :=
    { toFun := fun z a => z a.1 a.2.1 a.2.2
      invFun := fun x i => Matrix.of (fun u v => x (i,u,v))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Tree.select_matrices path Z l v R hs hl hp N hc H C

end
end AHT.Common.Pairing
