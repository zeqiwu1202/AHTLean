import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Chebyshev interpolation weights in the proof of Lemma A.1. -/
noncomputable section
open Finset Polynomial Polynomial.Chebyshev
open scoped Real
namespace AHT.LowerBound

def delta (L : ℕ) : ℝ := 1 / (4 * (L : ℝ)^2)

def node (L j : ℕ) : ℝ := (1 - Real.cos (j * π / L)) / 2

def weight (L j : ℕ) : ℝ :=
  eval (-delta L) (Lagrange.basis (range (L+1)) (node L) j)

variable {L j r : ℕ}

theorem delta_pos (hL : 1 ≤ L) : 0 < delta L := by
  unfold delta
  positivity

theorem delta_le_one (hL : 1 ≤ L) : delta L ≤ 1 := by
  have h : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold delta
  apply (div_le_iff₀ (by positivity : 0 < 4 * (L : ℝ)^2)).mpr
  nlinarith

theorem node_mem (L j : ℕ) : node L j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold node
  exact ⟨by linarith [Real.cos_le_one (j * π / L)],
         by linarith [Real.neg_one_le_cos (j * π / L)]⟩

theorem node_strictMono (hL : 1 ≤ L) :
    StrictMonoOn (node L) (↑(range (L+1)) : Set ℕ) := by
  intro j _ r hr hjr
  have h : (0 : ℝ) < L := by positivity
  have hrl : (r : ℝ) ≤ L := by
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)
  have hp : r * π / L ≤ π := (div_le_iff₀ h).mpr <| by
    rw [mul_comm π]
    exact mul_le_mul_of_nonneg_right hrl Real.pi_pos.le
  have ha : j * π / L < r * π / L := by
    apply div_lt_div_of_pos_right _ h
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hjr) Real.pi_pos
  unfold node
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hp ha]

theorem interpolate (hL : 1 ≤ L) {p : ℝ[X]} (hp : p.natDegree ≤ L) :
    ∑ j ∈ range (L+1), weight L j * eval (node L j) p = eval (-delta L) p := by
  have hd : p.degree < ↑(#(range (L+1))) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have h := congrArg (eval (-delta L))
    (Lagrange.eq_interpolate (node_strictMono hL).injOn hd)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, mul_comm]
  rfl

theorem weight_sum (hL : 1 ≤ L) : ∑ j ∈ range (L+1), weight L j = 1 := by
  simpa using interpolate hL (p := 1) (by simp)

theorem weight_moment (hL : 1 ≤ L) {k : ℕ} (hk : k ≤ L) :
    ∑ j ∈ range (L+1), weight L j * node L j ^ k = (-delta L)^k := by
  simpa using interpolate hL (p := X^k) (by simpa using hk)

theorem weight_alternates (hL : 1 ≤ L) (hj : j ∈ range (L+1)) :
    weight L j * (-1)^j = |weight L j| := by
  have hprod : (∏ r ∈ (range (L+1)).erase j, if r < j then (-1 : ℝ) else 1) =
      (-1)^j := by
    have hp : ((range (L+1)).erase j).filter (· < j) = range j := by
      ext i
      simp only [mem_filter, mem_erase, mem_range]
      have := mem_range.mp hj
      omega
    rw [prod_ite, hp]
    simp
  have hs : 0 < weight L j * (-1)^j := by
    rw [← hprod, weight, Lagrange.basis, eval_prod, ← prod_mul_distrib]
    apply prod_pos
    intro r hr
    obtain ⟨hrj, hrL⟩ := mem_erase.mp hr
    have hn : -delta L - node L r < 0 := by
      linarith [delta_pos hL, (node_mem L r).1]
    rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
    by_cases h : r < j
    · rw [if_pos h, mul_neg_one]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg
        (inv_pos.mpr (sub_pos.mpr (node_strictMono hL hrL hj h))) hn)
    · rw [if_neg h, mul_one]
      exact mul_pos_of_neg_of_neg
        (inv_neg''.mpr (sub_neg.mpr (node_strictMono hL hj hrL (by omega)))) hn
  simpa [abs_mul, abs_pow] using (abs_of_pos hs).symm


private def scaledChebyshev (L : ℕ) : ℝ[X] :=
  (T ℝ (L : ℤ)).comp (1 - C 2 * X)

private theorem scaled_degree (L : ℕ) : (scaledChebyshev L).natDegree ≤ L := by
  rw [scaledChebyshev, natDegree_comp, natDegree_T, Int.natAbs_natCast]
  have h : (1 - C (2 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  simpa using Nat.mul_le_mul_left L h

private theorem scaled_at_node (hL : 1 ≤ L) (j : ℕ) :
    eval (node L j) (scaledChebyshev L) = (-1)^j := by
  rw [scaledChebyshev, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  have h : (L : ℝ) ≠ 0 := by positivity
  rw [show 1 - 2 * node L j = Real.cos (j * π / L) by unfold node; ring,
    T_real_cos, Int.cast_natCast, mul_div_cancel₀ _ h, Real.cos_nat_mul_pi]

theorem delta_cosh_bound (hL : 1 ≤ L) :
    1 + 2 * delta L ≤ Real.cosh (1 / L) := by
  have hd : delta L = ((1 / (L : ℝ)) / 2)^2 := by
    unfold delta
    field_simp
    ring
  have hc (x : ℝ) (hx : 0 ≤ x) : 1 + 2 * x^2 ≤ Real.cosh (2*x) := by
    have hs := Real.self_le_sinh_iff.mpr hx
    rw [Real.cosh_two_mul, Real.cosh_sq]
    nlinarith
  rw [hd]
  simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
    hc ((1 / (L : ℝ)) / 2) (by positivity)

theorem weight_variation (hL : 1 ≤ L) :
    ∑ j ∈ range (L+1), |weight L j| ≤ Real.cosh 1 := by
  have hint : ∑ j ∈ range (L+1), |weight L j| =
      eval (-delta L) (scaledChebyshev L) := by
    refine Eq.trans ?_ (interpolate hL (scaled_degree L))
    apply sum_congr rfl
    intro j hj
    rw [scaled_at_node hL, weight_alternates hL hj]
  rw [hint, scaledChebyshev, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    show 1 - 2 * -delta L = 1 + 2 * delta L by ring]
  have h : 1 ≤ 1 + 2 * delta L := by linarith [delta_pos hL]
  have hy := Real.arcosh_nonneg h
  have hh := (Real.cosh_le_cosh.mp ((Real.cosh_arcosh h).le.trans (delta_cosh_bound hL)))
  rw [abs_of_nonneg hy, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/L)] at hh
  rw [← Real.cosh_arcosh h, T_real_cosh, Int.cast_natCast]
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ (L : ℝ) * Real.arcosh (1 + 2 * delta L)), abs_one,
    mul_comm]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < L)).mp hh

theorem half_lt_mass_bound : 1/2 < 2 / (1 + Real.cosh 1) := by
  have h : 0 < 1 + Real.cosh 1 := by linarith [Real.cosh_pos 1]
  rw [lt_div_iff₀ h, Real.cosh_eq]
  linarith [Real.exp_one_lt_three, Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)]

end AHT.LowerBound
