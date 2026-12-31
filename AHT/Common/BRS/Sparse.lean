import Mathlib.Combinatorics.Colex
import AHT.Common.BRS.Cutoff

/-! Walsh digit sets indexed by positive integers. Padding their enumeration
with zeros bounds the number of omitted factors with fewer than κ digits. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

def digits (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

theorem digits_injective : Function.Injective digits := by
  intro a b h
  exact (sum_toFinset_bitIndices_two_pow a).symm.trans
    ((congrArg (fun s : Finset ℕ => ∑ j ∈ s, 2^j) h).trans (sum_toFinset_bitIndices_two_pow b))

theorem digit_le {n j : ℕ} (h : j ∈ digits n) : j ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h))

def pad (r : ℕ) (s : Finset ℕ) : Index r := fun i =>
  if h : i.val < s.card then ((s.equivFin.symm ⟨i,h⟩).val + 1) else 0

theorem pad_pos {r : ℕ} {s : Finset ℕ} {x : ℕ} {i : Fin r} (h : pad r s i = x+1) :
    x ∈ s := by
  unfold pad at h
  split at h
  · rw [← Nat.succ.inj h]
    exact Subtype.property _
  · omega

theorem pad_hits {r : ℕ} {s : Finset ℕ} (hs : #s ≤ r) {x : ℕ} (hx : x ∈ s) :
    ∃ i, pad r s i = x+1 := by
  let j := s.equivFin ⟨x,hx⟩
  refine ⟨⟨j,j.isLt.trans_le hs⟩,?_⟩
  rw [pad,dif_pos j.isLt]
  exact congrArg (fun z : s => z.val + 1) (s.equivFin.symm_apply_apply _)

theorem pad_inj {r : ℕ} {s t : Finset ℕ} (hs : #s ≤ r) (ht : #t ≤ r)
    (h : pad r s = pad r t) : s = t := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := pad_hits hs hx
    rw [h] at hi
    exact pad_pos hi
  · intro hx
    obtain ⟨i,hi⟩ := pad_hits ht hx
    rw [← h] at hi
    exact pad_pos hi

def sparse (κ m : ℕ) := {n ∈ range (m+1) | #(digits n) < κ}

theorem sparse_card (κ m : ℕ) : #(sparse κ m) ≤ (Nat.log 2 m+2)^(κ-1) := by
  rw [← card_box]
  apply card_le_card_of_injOn (fun n => pad (κ-1) (digits n))
  · intro n hn
    have he : n ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)
    rw [mem_coe,mem_box]
    intro i
    simp only [pad]
    split
    · rename_i hi
      have := (digit_le (((digits n).equivFin.symm ⟨i,hi⟩).property)).trans
        (Nat.log_monotone (b := 2) he)
      omega
    · omega
  · intro a ha b hb hh
    exact digits_injective (pad_inj (by have := (mem_filter.mp ha).2; omega)
      (by have := (mem_filter.mp hb).2; omega) hh)

end AHT.Common.BRS
