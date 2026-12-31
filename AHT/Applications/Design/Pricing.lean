import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! Realized own-price derivatives at fixed market shares and the
first-order condition for a firm's own set of prices. -/
noncomputable section
open Matrix
namespace AHT.Applications.Design.Pricing

variable {I : Type} [Fintype I] [DecidableEq I]

def move (p : I → ℝ) (j : I) (t : ℝ) := Function.update p j t

omit [Fintype I] in
theorem coordinate (p : I → ℝ) (j : I) :
    HasDerivAt (move p j) (Pi.single j 1) (p j) := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [move,Function.update_self,Pi.single_eq_same] using hasDerivAt_id' (p j)
  simp only [move,Function.update_of_ne hi,Pi.single_eq_of_ne hi]
  exact hasDerivAt_const _ _

theorem inverse_price {p d : I → ℝ} {δ : ℝ → I → ℝ}
    {S : (I → ℝ) × (I → ℝ) → I → ℝ}
    {L : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ)}
    {A B : Matrix I I ℝ} (j : I) (h : HasFDerivAt S L (p,δ (p j)))
    (hL : ∀ x y, L (x,y) = A *ᵥ y + B *ᵥ x)
    (hA : IsUnit A.det) (hd : HasDerivAt δ d (p j))
    (hs : ∀ᶠ t in nhds (p j), S (move p j t, δ t) = S (p,δ (p j))) :
    deriv (fun t => δ t j - 1) (p j) = -(A⁻¹ * B) j j := by
  have h' : HasFDerivAt S L (move p j (p j),δ (p j)) := by simpa [move] using h
  have hc := h'.comp_hasDerivAt (p j) ((coordinate p j).prodMk hd)
  have he := hc.unique ((hasDerivAt_const (p j) (S (p,δ (p j)))).congr_of_eventuallyEq hs)
  rw [hL] at he
  have hm := congrArg (A⁻¹ *ᵥ ·) he
  dsimp only at hm
  rw [mulVec_add,mulVec_mulVec,nonsing_inv_mul _ hA,one_mulVec,
    mulVec_mulVec,mulVec_zero,mulVec_single] at hm
  rw [((hasDerivAt_pi.mp hd j).sub_const 1).deriv]
  simpa using congrFun (eq_neg_of_add_eq_zero_left hm) j

omit [Fintype I] in
theorem bertrand (firm : Finset I) (j : I) (hj : j ∈ firm)
    (p c : I → ℝ) (s : I → ℝ → ℝ) (ds : I → ℝ)
    (hs : ∀ i ∈ firm, HasDerivAt (s i) (ds i) (p j))
    (hm : IsLocalMax (fun t => ∑ i ∈ firm, (move p j t i - c i) * s i t) (p j)) :
    s j (p j) + ∑ i ∈ firm, (p i-c i)*ds i = 0 := by
  have hd (i : I) : HasDerivAt (fun t => move p j t i) (if i = j then 1 else 0) (p j) := by
    by_cases hi : i = j
    · subst i
      simpa only [move,Function.update_self,if_true] using hasDerivAt_id' (p j)
    simp only [move,Function.update_of_ne hi,if_neg hi]
    exact hasDerivAt_const _ _
  have he := hm.hasDerivAt_eq_zero
    (HasDerivAt.fun_sum (fun i hi => ((hd i).sub_const (c i)).mul (hs i hi)))
  simpa [Finset.sum_add_distrib,ite_mul,hj,move] using he

end AHT.Applications.Design.Pricing
