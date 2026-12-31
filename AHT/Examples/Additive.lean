import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Coordinate differences for overlapping additive blocks -/

open Finset
noncomputable section
namespace AHT.Examples.Additive

variable {I X : Type*} [DecidableEq I]

def hybrid (x z : I → X) (s : Finset I) (i : I) := if i ∈ s then x i else z i

def diff (f : Finset I → ℝ) (s : Finset I) :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^(s.card - t.card) * f t

theorem insert_diff (f : Finset I → ℝ) {s : Finset I} {i : I} (hi : i ∉ s) :
    diff f (insert i s) = diff (fun t => f (insert i t)) s - diff f s := by
  unfold diff
  rw [sum_powerset_insert hi, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have hu := mem_powerset.mp ht
  have ht' := card_le_card hu
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono hu hi),
    Nat.add_sub_add_right, show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
  ring

theorem recover (s : Finset I) (f : Finset I → ℝ) :
    ∑ t ∈ s.powerset, diff f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [diff]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have he (t : Finset I) (ht : t ∈ s.powerset) :
        diff f (insert i t) = diff (fun u => f (insert i u)) t - diff f t :=
      insert_diff f (notMem_mono (mem_powerset.mp ht) hi)
    rw [sum_congr rfl he, sum_sub_distrib, ih, ih]
    ring

theorem cancel (f : Finset I → ℝ) {s : Finset I} {i : I} (hi : i ∈ s)
    (h : ∀ t, f (insert i t) = f t) : diff f s = 0 := by
  have hh := insert_diff f (notMem_erase i s)
  rw [insert_erase hi] at hh
  simp_rw [h] at hh
  exact hh.trans (sub_self _)

def Depends (f : (I → X) → ℝ) (t : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ t, x i = y i) → f x = f y

theorem missing {f : (I → X) → ℝ} {t s : Finset I} (hf : Depends f t) (hu : ¬ t ⊇ s)
    (x z : I → X) : diff (f ∘ hybrid x z) s = 0 := by
  obtain ⟨i, hi, ht⟩ := not_subset.mp hu
  refine cancel _ hi ?_
  intro u
  apply hf
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact ht hj
  simp [hybrid,hji]

variable {K : Type*} [Fintype K]

def sumBlocks (a : ℝ) (f : K → (I → X) → ℝ) (x : I → X) := a + ∑ k, f k x

theorem sum_diff (a : ℝ) (f : K → (I → X) → ℝ) (s : Finset I) (x z : I → X) :
    diff (sumBlocks a f ∘ hybrid x z) s = diff (fun _ => a) s +
      ∑ k, diff (f k ∘ hybrid x z) s := by
  simp only [diff, Function.comp_apply, sumBlocks, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := s.powerset)]

theorem vanish (a : ℝ) {f : K → (I → X) → ℝ} {t : K → Finset I} {s : Finset I}
    (hs : s.Nonempty) (hf : ∀ k, Depends (f k) (t k)) (hm : ∀ k, ¬s ⊆ t k)
    (x z : I → X) : diff (sumBlocks a f ∘ hybrid x z) s = 0 := by
  obtain ⟨i,hi⟩ := hs
  rw [sum_diff, cancel (fun _ => a) hi (fun _ => rfl), zero_add]
  exact sum_eq_zero fun k _ => missing (hf k) (hm k) x z

variable [Fintype I]

theorem cancellation [Nonempty I] (a : ℝ) {f : K → (I → X) → ℝ} {t : K → Finset I}
    (hf : ∀ k, Depends (f k) (t k)) (hm : ∀ k, t k ≠ univ)
    (x z : I → X) : diff (sumBlocks a f ∘ hybrid x z) univ = 0 :=
  vanish a univ_nonempty hf (fun k h => hm k (Subset.antisymm (subset_univ _) h)) x z

/-- This identity is pointwise even for nonmeasurable additive components. -/
theorem truncate (a : ℝ) {f : K → (I → X) → ℝ} {t : K → Finset I} {d : ℕ}
    (hf : ∀ k, Depends (f k) (t k)) (hd : ∀ k, (t k).card ≤ d)
    (x z : I → X) :
    sumBlocks a f x = ∑ s ∈ univ.powerset with s.card ≤ d,
      diff (sumBlocks a f ∘ hybrid x z) s := by
  have he : hybrid x z univ = x := by ext; simp [hybrid]
  refine Eq.trans (show sumBlocks a f x =
    ∑ s ∈ univ.powerset, diff (sumBlocks a f ∘ hybrid x z) s by
      rw [recover, Function.comp_apply,he]) ?_
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  split
  · rfl
  · next h =>
    exact vanish a (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge h))) hf
      (fun k hsub => h ((card_le_card hsub).trans (hd k))) x z

end AHT.Examples.Additive
