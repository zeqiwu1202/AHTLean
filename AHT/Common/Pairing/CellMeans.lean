import AHT.Common.Pairing.Permutations
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Univariate means of monomials on the regular child grid -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open Polynomial

variable {q κ : ℕ}

/-- Average of x^d on the j-th cell of the q-grid. -/
def mean (j : Fin q) (d : Fin (κ+1)) : ℝ :=
  (((j.val : ℝ)+1)^(d.val+1) - (j.val : ℝ)^(d.val+1)) /
    (((d.val : ℝ)+1) * (q:ℝ)^d.val)

theorem mean_zero (j : Fin q) : mean j (0 : Fin (κ+1)) = 1 := by simp [mean]

theorem mean_sum (hq : 0 < q) (d : Fin (κ+1)) :
    ∑ j : Fin q, mean j d = (q:ℝ) / (d.val+1) := by
  have hp : (q:ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have ht : ∑ j : Fin q, (((j.val : ℝ)+1)^(d.val+1) - (j.val : ℝ)^(d.val+1)) =
      (q:ℝ)^(d.val+1) := by
    have h := Finset.sum_range_sub (fun j => (j:ℝ)^(d.val+1)) q
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa using h
  unfold mean
  rw [← Finset.sum_div,ht,pow_succ]
  field_simp

theorem coefficients_zero (hq : κ < q) (c : Fin (κ+1) → ℝ)
    (h : ∀ j : Fin q, ∑ d, c d * mean j d = 0) : c = 0 := by
  let a (d : Fin (κ+1)) := c d / (((d.val:ℝ)+1)*(q:ℝ)^d.val)
  let p : Polynomial ℝ := ∑ d, C (a d) * X^(d.val+1)
  have hd : p.natDegree ≤ κ+1 :=
    natDegree_sum_le_of_forall_le _ _ fun d _ =>
      (natDegree_C_mul_X_pow_le _ _).trans d.isLt
  have hs (j : Fin q) : p.eval ((j.val:ℝ)+1) - p.eval (j.val:ℝ) = 0 := by
    rw [← h j]
    simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold a mean
    ring
  have he (j : ℕ) (hj : j ≤ q) : p.eval (j:ℝ) = 0 := by
    induction j with
    | zero => simp [p,eval_finsetSum]
    | succ j ih =>
      have ht := hs ⟨j,hj⟩
      rw [Nat.cast_succ]
      exact (sub_eq_zero.mp ht).trans (ih (by omega))
  have hp : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := fun j : Fin (q+1) => (j.val : ℝ))
    · exact (Nat.cast_injective (R := ℝ)).comp Fin.val_injective
    · exact fun j => he j.val (Nat.le_of_lt_succ j.isLt)
    · rw [Fintype.card_fin]; omega
  funext d
  have ht : a d = 0 := by
    have hc : p.coeff (d.val+1) = a d := by
      simp only [p,finsetSum_coeff,coeff_C_mul_X_pow,Nat.add_right_cancel_iff,
        Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← hc,hp,coeff_zero]
  have hpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hq)
  exact (div_eq_zero_iff.mp ht).resolve_right (by positivity)

theorem decompose {I : Type} [Fintype I] [DecidableEq I] (v : I → ℝ) :
    ∑ i, v i • Pi.single i (1:ℝ) = v := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem mean_span (hq : κ < q) :
    Submodule.span ℝ (Set.range (mean (q := q) (κ := κ))) = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,h⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let c := fun d => f (Pi.single d (1:ℝ))
  have he (v : Fin (κ+1) → ℝ) : f v = ∑ d, c d * v d := by
    have hs := congrArg f (decompose v)
    rw [map_sum] at hs
    rw [← hs]
    exact Finset.sum_congr rfl fun d _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hc := coefficients_zero hq c (fun j => (he _).symm.trans
    (h (Submodule.subset_span (Set.mem_range_self j))))
  apply hf
  exact LinearMap.ext fun v => by rw [he,hc]; simp

end
end AHT.Common.Pairing.Grid
