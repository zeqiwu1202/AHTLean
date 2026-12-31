import AHT.Common.Pairing.WalshDigits
import AHT.Common.BRS.Local

/-! # Binary digits and orthogonality on each common derivative order -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open AHT.Common.BRS

variable {s d κ : ℕ}

def bits (i : Fin (2^s)) (a : Fin s) := i.val.testBit a.rev.val

def bitEquiv (s : ℕ) : Fin (2^s) ≃ (Fin s → Bool) := by
  apply Equiv.ofBijective bits
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  intro i j he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < s
  · simpa only [bits,Fin.rev_rev] using congrFun he (Fin.rev ⟨k,hk⟩)
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hk)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le h),Nat.testBit_lt_two_pow (j.isLt.trans_le h)]

def digitSet (s m : ℕ) := Finset.univ.filter fun j : Fin s => j.val ∈ digits m

theorem digit_lt {m j : ℕ} (hm : m < 2^s) (hj : j ∈ digits m) : j < s := by
  by_contra! h
  exact hm.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)))

theorem recover {m n : ℕ} (hm : m < 2^s) (hn : n < 2^s)
    (he : digitSet s m = digitSet s n) : m = n := by
  apply digits_injective
  ext i
  by_cases hi : i < s
  · simpa [digitSet] using (show (⟨i,hi⟩ : Fin s) ∈ digitSet s m ↔
      (⟨i,hi⟩ : Fin s) ∈ digitSet s n by rw [he])
  · exact iff_of_false (mt (digit_lt hm) hi) (mt (digit_lt hn) hi)

def value (m : ℕ) (i : Fin (2^s)) := product (digitSet s m) (bits i)

theorem value_sq (m : ℕ) (i : Fin (2^s)) : (value m i)^2 = 1 := product_sq _ _

theorem value_zero (i : Fin (2^s)) : value 0 i = 1 := by
  simp [value,product,digitSet,digits]

theorem value_orth {m n : ℕ} (hm : m < 2^s) (hn : n < 2^s) (hne : m ≠ n) :
    ∑ i : Fin (2^s), value m i * value n i = 0 := by
  refine (Equiv.sum_comp (bitEquiv s)
    (fun v => product (digitSet s m) v * product (digitSet s n) v)).trans ?_
  exact product_sum_zero (mt (recover hm hn) hne)

def order (κ m : ℕ) : Fin (κ+1) := ⟨min κ m,by omega⟩

theorem tensor_orth {K : Type} [Fintype K] (e : K ≃ (Fin d → Fin (2^s)))
    {j k : Fin d → ℕ} (hj : ∀ a, j a - κ < 2^s) (hk : ∀ a, k a - κ < 2^s)
    (hne : j ≠ k) (he : ∀ a, order κ (j a) = order κ (k a)) :
    ∑ i, (∏ a, value (j a - κ) (e i a)) * ∏ a, value (k a - κ) (e i a) = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  have hne' : j a - κ ≠ k a - κ := by
    have h := Fin.ext_iff.mp (he a)
    simp only [order] at h
    omega
  rw [Equiv.sum_comp e (fun i =>
    (∏ a, value (j a - κ) (i a)) * ∏ a, value (k a - κ) (i a))]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun a i => value (j a - κ) i * value (k a - κ) i)]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (value_orth (hj a) (hk a) hne')

end
end AHT.Common.Pairing.Walsh
