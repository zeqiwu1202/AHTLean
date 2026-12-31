import AHT.Common.Pairing.WalshDigits

/-! # Signed powers and one-step differences on a binary cube -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

variable {δ : Type} [DecidableEq δ] [Fintype δ]

/-- A unit digit contributes zero. A zero digit contributes w d. -/
def residual (w : δ → ℝ) (x : δ → Bool) := ∑ d, if x d then 0 else w d

def powerSum (D : Finset δ) (w : δ → ℝ) (c : ℝ) (n : ℕ) :=
  ∑ x, product D x * (c + residual w x)^n

def stepSum (D : Finset δ) (w : δ → ℝ) (c z : ℝ) (n : ℕ) :=
  ∑ x, product D x * (((c + residual w x) + z)^n - (c + residual w x)^n)

theorem step_expand (D : Finset δ) (w : δ → ℝ) (c z : ℝ) (n : ℕ) :
    stepSum D w c z n = ∑ k ∈ Finset.range n,
      powerSum D w c k * z^(n-k) * (n.choose k : ℝ) := by
  have he (a : ℝ) : (a+z)^n - a^n =
      ∑ k ∈ Finset.range n, a^k * z^(n-k) * (n.choose k : ℝ) := by
    rw [add_pow,Finset.sum_range_succ]
    simp
  simp only [stepSum,he,Finset.mul_sum,powerSum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem residual_update (d : δ) (w : δ → ℝ) (x : δ → Bool) :
    residual w x = residual (Function.update w d 0) x + if x d then 0 else w d := by
  unfold residual
  conv_lhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d)]
  congr 1
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d)]
  rw [Function.update_self,ite_self,add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem residual_flip (d : δ) (w : δ → ℝ) (x : δ → Bool) :
    residual (Function.update w d 0) (flip d x) =
      residual (Function.update w d 0) x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : j = d
  · subst j; simp
  · simp [flip,he]

theorem flip_sum (D : Finset δ) (d : δ) (hd : d ∉ D)
    (w : δ → ℝ) (c : ℝ) (n : ℕ) :
    2 * powerSum (insert d D) w c n = stepSum D (Function.update w d 0) c (w d) n := by
  let F := fun x => product (insert d D) x * (c + residual w x)^n
  change 2 * ∑ x, F x = _
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp (flip d) F]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : product (insert d D) x = (if x d then (-1:ℝ) else 1) * product D x :=
    Finset.prod_insert hd
  unfold F
  rw [product_flip,if_pos (Finset.mem_insert_self _ _),he,residual_update d w x,
    residual_update d w (flip d x),residual_flip]
  cases hx : x d <;> simp [flip,hx] <;> ring

theorem step_lower {D : Finset δ} {w : δ → ℝ} {c : ℝ}
    (h : ∀ n < D.card, powerSum D w c n = 0) (z : ℝ) {n : ℕ} (hn : n ≤ D.card) :
    stepSum D w c z n = 0 := by
  rw [step_expand]
  exact Finset.sum_eq_zero fun k hk => by
    rw [h k ((Finset.mem_range.mp hk).trans_le hn),zero_mul,zero_mul]

theorem step_top {D : Finset δ} {w : δ → ℝ} {c : ℝ}
    (h : ∀ n < D.card, powerSum D w c n = 0) (ht : 0 < powerSum D w c D.card)
    {z : ℝ} (hz : 0 < z) : 0 < stepSum D w c z (D.card+1) := by
  rw [step_expand,Finset.sum_range_succ,Finset.sum_eq_zero (s := Finset.range D.card)
    (by intro k hk; rw [h k (Finset.mem_range.mp hk),zero_mul,zero_mul]),zero_add]
  exact mul_pos (mul_pos ht (pow_pos hz _)) (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ _)))

theorem power_signed (D : Finset δ) (w : δ → ℝ) (c : ℝ) (hw : ∀ d ∈ D, 0 < w d) :
    (∀ n < D.card, powerSum D w c n = 0) ∧ 0 < powerSum D w c D.card := by
  induction D using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨by simp,?_⟩
    simp [powerSum,product]
  | @insert d D hd ih =>
    obtain ⟨h,ht⟩ := ih (Function.update w d 0) (fun j hj => by
      rw [Function.update_of_ne (show j ≠ d from by rintro rfl; contradiction)]
      exact hw _ (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hd]
    constructor
    · intro n hn
      have hh := flip_sum D d hd w c n
      rw [step_lower h _ (Nat.le_of_lt_succ hn)] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    · have hh := step_top h ht (hw d (Finset.mem_insert_self _ _))
      rw [← flip_sum D d hd] at hh
      linarith

end
end AHT.Common.Pairing.Walsh
