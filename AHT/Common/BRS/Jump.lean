import AHT.Common.BRS.Weight

/-! A bound on the jump at a weight, uniform in all tie orderings. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

def tail (x : Index (d+1)) : Index d := fun i => x i.succ

theorem split (κ : ℕ) (x : Index (d+1)) :
    total κ x = weight κ (x 0) + total κ (tail x) := Fin.sum_univ_succ _

def shift (κ : ℕ) (x : Index (d+1)) : Index (d+1) :=
  fun i => if i = 0 then x 0 - weight κ (x 0) else x i

theorem tail_shift (κ : ℕ) (x : Index (d+1)) : tail (shift κ x) = tail x := by
  funext i
  simp [shift,tail]

theorem shift_lt (x : Index (d+1)) (h : x 0 ≠ 0) : total κ (shift κ x) < total κ x := by
  rw [split,tail_shift,split κ x,Nat.add_lt_add_iff_right]
  apply lt_of_le_of_lt (weight_le _ _)
  have := (weight_bound κ (x 0)).2.2 (by omega)
  simp [shift]
  omega

theorem eq_at_head {x y : Index (d+1)} (h : tail x = tail y) (h' : x 0 = y 0) : x = y := by
  funext i
  exact Fin.cases h' (fun j => congrFun h j) i

theorem shift_inj {x y : Index (d+1)} (he : total κ x = total κ y)
    (hs : shift κ x = shift κ y) : x = y := by
  have h : tail x = tail y := by simpa only [tail_shift] using congrArg tail hs
  apply eq_at_head h
  rw [split,split κ y,h] at he
  have h₁ := congrFun hs 0
  simp [shift] at h₁
  have hx := weight_le κ (x 0)
  have hy := weight_le κ (y 0)
  omega

theorem jump (κ d t : ℕ) :
    #(complete κ (d+1) t) ≤ 2 * #(below κ (d+1) t) + (2*t+1)^d := by
  let S := complete κ (d+1) t
  let T := {x ∈ S | ¬ total κ x < t}
  have ht (x) (h : x ∈ T) : total κ x = t :=
    le_antisymm (mem_complete.mp (mem_filter.mp h).1) (le_of_not_gt (mem_filter.mp h).2)
  have h₀ : #{x ∈ T | x 0 = 0} ≤ (2*t+1)^d := by
    rw [← card_box]
    apply card_le_card_of_injOn tail
    · intro x hx
      rw [mem_coe,mem_box]
      intro i
      have hh := ht x (mem_filter.mp hx).1
      have := position_le (κ := κ) (x := x) i.succ
      unfold tail
      omega
    · intro x hx y hy hxy
      exact eq_at_head hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have h₁ : #{x ∈ T | ¬ x 0 = 0} ≤ #(below κ (d+1) t) := by
    apply card_le_card_of_injOn (shift κ)
    · intro x hx
      exact mem_below.mpr ((shift_lt x (mem_filter.mp hx).2).trans_eq (ht x (mem_filter.mp hx).1))
    · intro x hx y hy hxy
      exact shift_inj ((ht x (mem_filter.mp hx).1).trans (ht y (mem_filter.mp hy).1).symm) hxy
  have a : #(below κ (d+1) t) + #T = #(complete κ (d+1) t) :=
    card_filter_add_card_filter_not (s := S) (fun x => total κ x < t)
  have b := card_filter_add_card_filter_not (s := T) (fun x => x 0 = 0)
  omega

end AHT.Common.BRS
