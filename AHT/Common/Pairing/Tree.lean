import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # Infinite labelled trees and their finite prefixes -/

namespace AHT.Common.Pairing
noncomputable section

abbrev Tree (ι A : Type) := List ι → A

namespace Tree

variable {ι A : Type}

def node (a : A) (u : ι → Tree ι A) : Tree ι A
  | [] => a
  | i :: w => u i w

def child (t : Tree ι A) (i : ι) : Tree ι A := fun w => t (i :: w)

def atPath (t : Tree ι A) (p : List ι) : Tree ι A := fun w => t (p ++ w)

@[simp] theorem node_nil (a : A) (u : ι → Tree ι A) : node a u [] = a := rfl
@[simp] theorem child_node (a : A) (u : ι → Tree ι A) (i : ι) : child (node a u) i = u i := rfl
@[simp] theorem node_eta (t : Tree ι A) : node (t []) (child t) = t := by
  funext w
  cases w <;> rfl

def Agree (h : ℕ) (r t : Tree ι A) := ∀ p, p.length < h → r p = t p

theorem Agree.step {h : ℕ} {r t : Tree ι A} :
    Agree (h+1) r t ↔ r [] = t [] ∧ ∀ i, Agree h (child r i) (child t i) := by
  constructor
  · intro H
    exact ⟨H [] (Nat.succ_pos _),fun i p hp => H (i :: p) (Nat.succ_lt_succ hp)⟩
  · rintro ⟨H,H'⟩ (_|⟨i,p⟩) hp
    · exact H
    · exact H' i p (Nat.lt_of_succ_lt_succ hp)

variable [DecidableEq ι]

def replace : List ι → Tree ι A → Tree ι A → Tree ι A
  | [], _, y => y
  | i :: p, t, y => node (t []) (Function.update (child t) i (replace p (child t i) y))

theorem agree_replace (p : List ι) (t y : Tree ι A) : Agree p.length t (replace p t y) := by
  induction p generalizing t with
  | nil => intro w hw; simp at hw
  | cons i p ih =>
    rw [List.length_cons,Agree.step,replace]
    refine ⟨rfl,fun j => ?_⟩
    rw [child_node]
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact ih _
    · rw [Function.update_of_ne h]; exact fun _ _ => rfl

theorem replace_self (p : List ι) (t : Tree ι A) : replace p t (atPath t p) = t := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    rw [replace]
    change node _ (Function.update _ _ (replace _ _ (atPath (child t i) p))) = _
    rw [ih,Function.update_eq_self,node_eta]

def nodes (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => 1 + b * nodes b h

end Tree
end
end AHT.Common.Pairing
