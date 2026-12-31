import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting complete weight levels for the balanced spline sieve. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

abbrev Index (d : ℕ) := Fin d → ℕ

def weight (κ k : ℕ) := if k ≤ κ then k else κ + 2 ^ Nat.log 2 (k-κ)

theorem weight_bound (κ k : ℕ) : weight κ k ≤ k ∧ k+1 ≤ 2*weight κ k+1 ∧
    (0 < k → k < 2*weight κ k) := by
  unfold weight
  split
  · omega
  · have h₁ := Nat.pow_log_le_self 2 (show k-κ ≠ 0 by omega)
    have h₂ := Nat.lt_pow_succ_log_self (b := 2) (by decide) (k-κ)
    rw [pow_succ] at h₂
    omega

theorem weight_le (κ k : ℕ) : weight κ k ≤ k := (weight_bound κ k).1

theorem weight_zero (κ : ℕ) : weight κ 0 = 0 := by simp [weight]

def total (κ : ℕ) (x : Index d) := ∑ i, weight κ (x i)

def box (d n : ℕ) : Finset (Index d) := Fintype.piFinset fun _ => range n

@[simp] theorem card_box (d n : ℕ) : #(box d n) = n^d := by
  simp [box,Fintype.card_piFinset]

@[simp] theorem mem_box {n : ℕ} {x : Index d} : x ∈ box d n ↔ ∀ i, x i < n := by
  simp [box,Fintype.mem_piFinset]

theorem position_le {x : Index d} (i : Fin d) : x i ≤ 2*total κ x := by
  have h : weight κ (x i) ≤ total κ x :=
    single_le_sum (f := fun j => weight κ (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have := (weight_bound κ (x i)).2.1
  omega

def complete (κ d t : ℕ) := {x ∈ box d (2*t+1) | total κ x ≤ t}

def below (κ d t : ℕ) := {x ∈ complete κ d t | total κ x < t}

@[simp] theorem mem_complete {x : Index d} : x ∈ complete κ d t ↔ total κ x ≤ t := by
  rw [complete,mem_filter,mem_box]
  exact ⟨And.right,fun h => ⟨fun i => by have := position_le (κ := κ) (x := x) i; omega,h⟩⟩

@[simp] theorem mem_below {x : Index d} : x ∈ below κ d t ↔ total κ x < t := by
  simp only [below,mem_filter,mem_complete,and_iff_right_of_imp (fun h => le_of_lt h)]

theorem complete_bounds (κ d t : ℕ) :
    (t/d+1)^d ≤ #(complete κ d t) ∧ #(complete κ d t) ≤ (2*t+1)^d := by
  constructor
  · rw [← card_box]
    apply card_le_card
    intro x hx
    rw [mem_complete]
    have h : ∑ i, weight κ (x i) ≤ ∑ _i : Fin d, t/d :=
      sum_le_sum fun i _ => (weight_le _ _).trans (Nat.le_of_lt_succ (mem_box.mp hx i))
    exact h.trans (by simpa using Nat.mul_div_le t d :
      (∑ _i : Fin d, t/d) ≤ t)
  · rw [← card_box]
    exact card_le_card (filter_subset _ _)

end AHT.Common.BRS
