import AHT.Applications.Symmetry.Pairs

/-! Exact supports and cardinalities of the normalized interaction
sums. The cumulative count condition ensures at least two competitors. -/
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C] [DecidableEq C]
    [DecidableEq G]
variable {g : C → G} {r r' : G} {s u : Finset C} {m n : BRS.Index v}

abbrev shell (v t : ℕ) := BRS.exactLevel 2 v t
def count (v t : ℕ) := #(shell v t)
def Eligible (g : C → G) (r : G) (v t : ℕ) :=
  0 < t ∧ 0 < count v t ∧ (∑ i ∈ Icc 1 t, count v i) < #(group g r)

omit [DecidableEq C] in
theorem Eligible.enough (h : Eligible g r v t) : 2 ≤ #(group g r) := by
  have ht : t ∈ Icc 1 t := mem_Icc.mpr ⟨h.1,le_rfl⟩
  have he := single_le_sum (f := count v) (fun i _ => Nat.zero_le _) ht
  exact Nat.succ_le_of_lt (lt_of_le_of_lt ((show 1 ≤ count v t from h.2.1).trans he) h.2.2)

omit [DecidableEq C] in
theorem Eligible.pair (h : Eligible g r v t) : (pairs g r).Nonempty := by
  rw [← card_pos,pairs_card]
  exact Nat.choose_pos h.enough

omit [Fintype C] in
theorem recover_pair (ht : 0 < BRS.total 2 m) (hn : 0 < BRS.total 2 n)
    (he : fill p s m = fill p u n) : s = u := by
  have aux {l k : BRS.Index v} {a b : Finset C}
      (hh : 0 < BRS.total 2 l) (he : fill p a l = fill p b k) : a ⊆ b := by
    intro i hi
    obtain ⟨j,hj⟩ := nonzero_coord hh
    by_contra hu
    have h := congrFun he (.inr (i,j))
    simp [fill,hi,hu,hj] at h
  exact Subset.antisymm (aux ht he) (aux hn he.symm)

theorem recover (hs : s ∈ pairs g r) (hu : u ∈ pairs g r')
    (ht : 0 < BRS.total 2 m) (hn : 0 < BRS.total 2 n)
    (he : fill p s m = fill p u n) : s = u ∧ m = n ∧ r = r' := by
  obtain rfl := recover_pair ht hn he
  obtain ⟨j,hj⟩ := card_pos.mp ((mem_pairs.mp hs).2.symm ▸ (show 0 < 2 by decide) : 0 < #s)
  refine ⟨rfl,?_,((mem_pairs.mp hs).1 j hj).symm.trans ((mem_pairs.mp hu).1 j hj)⟩
  funext i
  simpa [fill,hj] using congrFun he (.inr (j,i))

def pairSet (p : ℕ) (g : C → G) (r : G) (m : BRS.Index v) :=
  (pairs g r).image fun s => fill p s m

theorem pairSet_card (p : ℕ) (g : C → G) (r : G) (h : 0 < BRS.total 2 m) :
    #(pairSet p g r m) = (#(group g r)).choose 2 := by
  rw [pairSet,card_image_of_injOn,pairs_card]
  exact fun _ _ _ _ he => recover_pair h h he

def combined (p v : ℕ) (g : C → G) (r : G) (t : ℕ) :=
  ((shell v t) ×ˢ (pairs g r)).image fun z => fill p z.2 z.1

theorem fill_inj (p : ℕ) (g : C → G) (r : G) (v : ℕ) (ht : 0 < t) :
    Set.InjOn (fun z : BRS.Index v × Finset C => fill p z.2 z.1)
      (↑((shell v t) ×ˢ (pairs g r))) := by
  rintro ⟨m,s⟩ h ⟨n,u⟩ h' he
  obtain ⟨hm,hs⟩ := mem_product.mp h
  obtain ⟨hn,hu⟩ := mem_product.mp h'
  obtain ⟨h₁,h₂,_⟩ := recover hs hu
    ((BRS.mem_exact.mp hm).symm ▸ ht : 0 < BRS.total 2 m)
    ((BRS.mem_exact.mp hn).symm ▸ ht : 0 < BRS.total 2 n) he
  exact Prod.ext h₂ h₁

theorem combined_card (p : ℕ) (g : C → G) (r : G) (v : ℕ) (ht : 0 < t) :
    #(combined p v g r t) = (#(group g r)).choose 2 * count v t := by
  rw [combined,card_image_of_injOn (fill_inj p g r v ht),card_product,pairs_card,mul_comm]
  rfl

theorem combined_ne (p : ℕ) (h : Eligible g r v t) : (combined p v g r t).Nonempty := by
  rw [← card_pos,combined_card p g r v h.1]
  exact Nat.mul_pos (Nat.choose_pos h.enough) h.2.1

theorem mem_combined {k : Multi p v C} :
    k ∈ combined p v g r t ↔ ∃ m : BRS.Index v,
      BRS.total 2 m = t ∧ ∃ s ∈ pairs g r, fill p s m = k := by
  simp [combined,shell,mem_image,mem_product,Prod.exists,and_assoc,exists_and_left]

theorem combined_unique {k : Multi p v C} {t' : ℕ} (ht : 0 < t) (ht' : 0 < t')
    (hk : k ∈ combined p v g r t) (hk' : k ∈ combined p v g r' t') :
    r = r' ∧ t = t' := by
  obtain ⟨m,rfl,s,hs,rfl⟩ := mem_combined.mp hk
  obtain ⟨n,rfl,u,hu,he⟩ := mem_combined.mp hk'
  obtain ⟨_,h,hg⟩ := recover hs hu ht ht' he.symm
  exact ⟨hg,congrArg _ h⟩

end AHT.Applications.Symmetry
