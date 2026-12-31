import AHT.Common.Pairing.PolySpace

/-! # Affine moment recursion on a tree of permutations -/

namespace AHT.Common.Pairing.Tree
noncomputable section

variable {ι A E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]

structure Recurrence (Z : Tree ι A → E) where
  offset : A → E
  part : A → ι → E →ₗ[ℝ] E
  onto : ∀ a i, Function.Surjective (part a i)
  eqn : ∀ a u, Z (node a u) = offset a + ∑ i, part a i (Z (u i))

namespace Recurrence
variable [DecidableEq ι] {Z : Tree ι A → E} (R : Recurrence Z)

theorem update (a : A) (u : ι → Tree ι A) (i : ι) (y : Tree ι A) :
    Z (node a (Function.update u i y)) =
      Z (node a u) + R.part a i (Z y - Z (u i)) := by
  rw [R.eqn,R.eqn,← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => R.part a j (Z (u j))) (Finset.mem_univ i),
    Function.update_self,map_sub]
  have he : ∑ j ∈ Finset.univ.erase i, R.part a j (Z (Function.update u i y j)) =
      ∑ j ∈ Finset.univ.erase i, R.part a j (Z (u j)) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  abel

include R in
theorem affine (p : List ι) (t : Tree ι A) :
    ∃ (L : E →ₗ[ℝ] E) (b : E), Function.Surjective L ∧
      ∀ y, Z (replace p t y) = L (Z y) + b := by
  induction p generalizing t with
  | nil => exact ⟨LinearMap.id,0,Function.surjective_id,fun y => (add_zero _).symm⟩
  | cons i p ih =>
    obtain ⟨L,b,hL,h⟩ := ih (child t i)
    refine ⟨(R.part (t []) i).comp L,Z t + R.part (t []) i (b - Z (child t i)),
      (R.onto _ _).comp hL,fun y => ?_⟩
    rw [replace,R.update,node_eta,h,LinearMap.comp_apply,map_sub,map_add,map_sub]
    abel

include R in
theorem separates [Nontrivial ι] [Nonempty A] (hspan : spanDiff Z = ⊤) : Separates Z := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let a := Classical.choice ‹Nonempty A›
  let u : ι → Tree ι A := fun _ _ => a
  let mix (t v : Tree ι A) := node a (Function.update (Function.update u i t) j v)
  intro n f hf h
  refine separates_of_mix Z hspan (R.part a i) (R.part a j)
    (Z (node a u) - R.part a i (Z (u i)) - R.part a j (Z (u j)))
    (R.onto _ _) (R.onto _ _) mix ?_ hf h
  intro t v
  unfold mix
  rw [R.update,R.update,Function.update_of_ne hij.symm,map_sub,map_sub]
  abel

end Recurrence
end
end AHT.Common.Pairing.Tree
