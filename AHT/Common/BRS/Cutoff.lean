import AHT.Common.BRS.Order

/-! The true cutoff and its adjacent complete levels. The localized
contrast of scale q occupies positions comparable to 2^(q*d). -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

theorem tensor {n : ℕ} (ht : d*n < t) : box d (n+1) ⊆ below κ d t := by
  intro x hx
  rw [mem_below]
  apply lt_of_le_of_lt _ ht
  simpa [total] using sum_le_card_nsmul (univ : Finset (Fin d))
    (fun i => weight κ (x i)) n (fun i _ =>
    (weight_le _ _).trans (Nat.le_of_lt_succ (mem_box.mp hx i)))

def band (κ d h q : ℕ) := d*(κ + 2^(q+h))
def factor (κ d h : ℕ) := (2*(d*(κ + 2^h))+1)^d

theorem band_size (κ d h q : ℕ) [NeZero d] :
    2^(q*d) ≤ #(below κ d (band κ d h q)) ∧
    #(complete κ d (band κ d h q)) ≤ factor κ d h * 2^(q*d) := by
  constructor
  · have ht : d*(2^q-1) < band κ d h q := by
      unfold band
      apply Nat.mul_lt_mul_of_pos_left _ (NeZero.pos _)
      have hp : 0 < 2^q := Nat.pow_pos (by decide)
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right q h)
      omega
    have h₀ := card_le_card (tensor (κ := κ) ht)
    rwa [card_box,Nat.sub_add_cancel (Nat.pow_pos (by decide)),← pow_mul] at h₀
  · apply (complete_bounds _ _ _).2.trans
    unfold factor band
    rw [pow_mul,← mul_pow,pow_add]
    apply Nat.pow_le_pow_left
    have hp : 1 ≤ 2^q := Nat.pow_pos (by decide)
    have := Nat.mul_le_mul_left κ hp
    rw [mul_one] at this
    rw [Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul,mul_comm (2^h)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right this _))) hp

namespace Order
variable (o : Order κ d)

def first (n : ℕ) := (range n).image o.e
def cutoff (n : ℕ) := total κ (o.e (n-1))
def minus (n : ℕ) := below κ d (o.cutoff n)
def plus (n : ℕ) := complete κ d (o.cutoff n)

@[simp] theorem card_first (n : ℕ) : #(o.first n) = n := by
  rw [first,card_image_of_injective _ o.e.injective,card_range]

@[simp] theorem mem_first {n : ℕ} {x : Index d} :
    x ∈ o.first n ↔ o.e.symm x < n := by
  rw [first,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa using hi
  · intro h
    exact ⟨_,mem_range.mpr h,o.e.apply_symm_apply _⟩

theorem first_sub (n : ℕ) : o.first n ⊆ o.plus n := by
  intro x hx
  rw [first] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  exact mem_complete.mpr (o.mono (by omega : i ≤ n-1))

theorem under {n : ℕ} {x : Index d} (h : total κ x < o.cutoff n) :
    o.e.symm x < n-1 := by
  by_contra! hh
  have h' : o.cutoff n ≤ total κ (o.e (o.e.symm x)) := o.mono hh
  rw [o.e.apply_symm_apply] at h'
  exact h.not_ge h'

theorem sub_first (n : ℕ) : o.minus n ⊆ o.first n := by
  intro x hx
  rw [mem_first]
  exact (o.under (mem_below.mp hx)).trans_le (Nat.sub_le _ _)

theorem count {n : ℕ} (hn : 0 < n) :
    #(o.minus n) < n ∧ n ≤ #(o.plus n) := by
  have h : o.minus n ⊆ o.first (n-1) :=
    fun _ hx => o.mem_first.mpr (o.under (mem_below.mp hx))
  exact ⟨(card_le_card h).trans_lt (by rw [card_first]; omega),
    (o.card_first n).symm.trans_le (card_le_card (o.first_sub n))⟩

theorem included {n t : ℕ} (hn : #(complete κ d t) ≤ n) :
    complete κ d t ⊆ o.first n := by
  have h : t < total κ (o.e n) := by
    by_contra! ht
    have he : o.first (n+1) ⊆ complete κ d t := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_complete.mpr ((o.mono (Nat.le_of_lt_succ (mem_range.mp hi))).trans ht)
    have := (o.card_first (n+1)).symm.trans_le ((card_le_card he).trans hn)
    omega
  intro x hx
  rw [mem_first]
  by_contra! h'
  have he : total κ (o.e n) ≤ total κ (o.e (o.e.symm x)) := o.mono h'
  rw [o.e.apply_symm_apply] at he
  exact h.not_ge (he.trans (mem_complete.mp hx))

theorem scale_le [NeZero d] {n h q : ℕ} (hn : 0 < n)
    (hh : band κ d h q ≤ o.cutoff n) : 2^(q*d) < n := by
  have he : below κ d (band κ d h q) ⊆ o.minus n :=
    fun _ hx => mem_below.mpr ((mem_below.mp hx).trans_le hh)
  exact ((band_size κ d h q).1.trans (card_le_card he)).trans_lt (o.count hn).1

end Order
end AHT.Common.BRS
