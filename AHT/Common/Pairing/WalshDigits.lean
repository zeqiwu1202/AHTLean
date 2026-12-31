import AHT.Common.Pairing.WalshRank

/-! # Walsh products on digit cells -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

variable {δ : Type*} [DecidableEq δ]

def product (D : Finset δ) (x : δ → Bool) : ℝ := ∏ d ∈ D, if x d then -1 else 1

omit [DecidableEq δ] in
theorem product_sq (D : Finset δ) (x : δ → Bool) : product D x ^ 2 = 1 := by
  rw [product,← Finset.prod_pow]
  exact Finset.prod_eq_one fun d _ => by split <;> norm_num

def flip (d : δ) : Equiv.Perm (δ → Bool) :=
  let f : (δ → Bool) → (δ → Bool) := fun x a => if a = d then !(x a) else x a
  have h : Function.Involutive f := fun x => funext fun a => by
    by_cases ha : a = d <;> simp [f,ha]
  ⟨f,f,h,h⟩

theorem product_flip (d : δ) (D : Finset δ) (x : δ → Bool) :
    product D (flip d x) = if d ∈ D then -product D x else product D x := by
  have h (S : Finset δ) (hd : d ∉ S) : product S (flip d x) = product S x := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hn : a ≠ d := by rintro rfl; exact hd ha
    simp [flip,hn]
  split
  next hd =>
    have ht := h (D.erase d) (Finset.notMem_erase d D)
    unfold product at *
    rw [← Finset.mul_prod_erase D _ hd,← Finset.mul_prod_erase D (fun a =>
      if x a then (-1 : ℝ) else 1) hd,ht]
    cases hx : x d <;> simp [flip,hx]
  next hd => exact h D hd

variable [Fintype δ]

theorem product_sum_zero {D E : Finset δ} (h : D ≠ E) :
    ∑ x, product D x * product E x = 0 := by
  have ha : ∃ d, ¬ (d ∈ D ↔ d ∈ E) := by
    by_contra! he
    exact h (Finset.ext he)
  obtain ⟨d,hd⟩ := ha
  have he : ∑ x, product D x * product E x = - ∑ x, product D x * product E x := by
    apply (Equiv.sum_comp (flip d) (fun x => product D x * product E x)).symm.trans
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hD : d ∈ D <;> by_cases hE : d ∈ E <;> simp [product_flip,hD,hE] at hd ⊢
  linarith

def ofDigits {ι : Type*} [Fintype ι] {p : ℕ} (e : ι ≃ (δ → Bool))
    (D : Fin p → Finset δ) (h : Function.Injective D) : Walsh ι p where
  row i := WithLp.toLp _ fun j => product (D j) (e i)
  sign i j := product_sq (D j) (e i)
  gram a b := by
    change ∑ i, product (D a) (e i) * product (D b) (e i) = _
    split
    next hab =>
      subst b
      simp [← sq,product_sq]
    next hab =>
      rw [Equiv.sum_comp e (fun x => product (D a) x * product (D b) x)]
      exact product_sum_zero (mt (@h a b) hab)

end
end AHT.Common.Pairing.Walsh
