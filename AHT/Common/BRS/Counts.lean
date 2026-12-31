import AHT.Common.BRS.Local

/-! Exact finite bounds for both local spaces, including cells which lose
polynomial factors and the Walsh factors omitted for endpoint conditions. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

def slice (n : ℕ) (E : Finset ℕ) (i : Fin d) : Finset (Index d) :=
  Fintype.piFinset fun j => if j = i then E else range n

theorem card_slice (n : ℕ) (E : Finset ℕ) (i : Fin d) :
    #(slice n E i) = #E * n^(d-1) := by
  rw [slice,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i)]
  rw [if_pos rfl]
  congr 1
  have he : ∏ j ∈ univ.erase i, #(if j = i then E else range n) =
      ∏ _j ∈ univ.erase i, n :=
    prod_congr rfl (fun j hj => by rw [if_neg (mem_erase.mp hj).1,card_range])
  rw [he,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

theorem exception {S : Finset (Index d)} {n : ℕ} (hs : S ⊆ box d n)
    (E : Finset ℕ) (h : ∀ x ∈ S, ∃ i, x i ∈ E) : #S ≤ d * (#E*n^(d-1)) := by
  have he : S ⊆ univ.biUnion (slice n E) := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr fun j => ?_⟩
    split
    · subst j
      exact hi
    · exact mem_range.mpr (mem_box.mp (hs hx) j)
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  simp [card_slice]

theorem global_upper (κ d q t : ℕ) :
    #(complete κ d t) ≤ #(free κ d q t)*(2^q)^d + d*(κ*(2*t+1)^(d-1)) := by
  let S := complete κ d t
  let p := fun x : Index d => ∀ i, κ ≤ x i
  have h₁ : #(S.filter p) ≤ #(free κ d q t)*(2^q)^d := by
    rw [← card_box,← card_product]
    apply card_le_card_of_injOn (fun x => (lower κ q x,residual κ q x))
    · intro x hx
      exact mem_product.mpr ⟨restrict_mem (mem_filter.mp hx).1 q,residual_mem _ _ _⟩
    · intro x hx y hy hxy
      have h (z) (hz : z ∈ S.filter p) : raise κ q (lower κ q z,residual κ q z) = z :=
        funext fun i => recover ((mem_filter.mp hz).2 i) q
      exact (h x hx).symm.trans ((congrArg (raise κ q) hxy).trans (h y hy))
  have h₂ : #{x ∈ S | ¬ p x} ≤ d*(κ*(2*t+1)^(d-1)) := by
    conv_rhs => rw [← card_range κ]
    apply exception ((filter_subset _ _).trans (filter_subset _ _))
    intro x hx
    obtain ⟨i,hi⟩ := not_forall.mp (mem_filter.mp hx).2
    exact ⟨i,mem_range.mpr (lt_of_not_ge hi)⟩
  rw [← card_filter_add_card_filter_not (s := S) p]
  exact Nat.add_le_add h₁ h₂

def loss (κ m : ℕ) := κ+(Nat.log 2 (2*m)+2)^(κ-1)
def error (κ d m : ℕ) := d*(loss κ m*(κ+2*m+1)^(d-1))

theorem free_upper (κ d q t : ℕ) :
    #(free κ d q t) ≤ #(test κ d q t) + error κ d (t/2^q) := by
  let S := free κ d q t
  let p := fun x : Index d => ∀ i, κ ≤ #(digits (x i-κ))
  let m := t/2^q
  let E := range κ ∪ (sparse κ (2*m)).image (κ+·)
  have he : #E ≤ loss κ m := by
    apply (card_union_le _ _).trans
    rw [card_range]
    exact Nat.add_le_add_left (card_image_le.trans (sparse_card _ _)) _
  have h₂ : #{x ∈ S | ¬ p x} ≤ d*(#E*(κ+2*m+1)^(d-1)) := by
    apply exception ((filter_subset _ _).trans (filter_subset _ _))
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := not_forall.mp hn
    refine ⟨i,mem_union.mpr ?_⟩
    by_cases hh : κ ≤ x i
    · have h : x i < κ+2*m+1 := mem_box.mp (mem_filter.mp hx).1 i
      exact Or.inr (mem_image.mpr ⟨x i-κ,mem_filter.mpr ⟨mem_range.mpr (by omega),
        lt_of_not_ge hi⟩,Nat.add_sub_of_le hh⟩)
    · exact Or.inl (mem_range.mpr (lt_of_not_ge hh))
  rw [← card_filter_add_card_filter_not (s := S) p]
  exact Nat.add_le_add le_rfl (h₂.trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ he)))

theorem test_lower (κ d q t : ℕ) [NeZero κ] :
    #(test κ d q t)*(2^q)^d ≤ #(complete κ d t) := by
  have hk := NeZero.ne κ
  rw [← card_box,← card_product]
  apply card_le_card_of_injOn (raise κ q)
  · rintro ⟨x,r⟩ hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have he : total κ (raise κ q (x,r)) = budget κ q x := by
      refine sum_congr rfl fun i _ => lift_cost ?_ (mem_box.mp hb i)
      have hl := (mem_filter.mp ha).2 i
      by_contra! hh
      simp [Nat.sub_eq_zero_of_le hh,digits,hk] at hl
    exact mem_complete.mpr (he.trans_le (mem_free.mp (mem_filter.mp ha).1))
  · have inv (u : Index d × Index d) (hu : u ∈ test κ d q t ×ˢ box d (2^q)) :
        (lower κ q (raise κ q u), residual κ q (raise κ q u)) = u := by
      obtain ⟨ha,hb⟩ := mem_product.mp hu
      have hh (i) : κ ≤ u.1 i := by
        have hl := (mem_filter.mp ha).2 i
        by_contra! he
        simp [Nat.sub_eq_zero_of_le he.le,digits,hk] at hl
      exact Prod.ext (funext fun i => (project (hh i) (mem_box.mp hb i)).1)
        (funext fun i => (project (hh i) (mem_box.mp hb i)).2)
    intro x hx y hy hxy
    rw [← inv _ hx,hxy,inv _ hy]

end AHT.Common.BRS
