import AHT.Applications.Design.ZhuCriterion
import Mathlib.Analysis.Real.Pi.Bounds

/-! Classification of all four functions in DGP II. The witness for
the second null need not coincide pointwise with the generating function. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Zhu
open intervalIntegral
variable {f h : ℝ → ℝ} {a b : ℝ}

def φ (t : ℝ) := exp (-(t^2)/2) / √(2*π)
def f₁ (_ : ℝ) := (0:ℝ)
def f₂ (x : ℝ) := x - 4*φ (x-1)
def f₃ (x : ℝ) := x*(1-x)
def f₄ (x : ℝ) := x - 8*φ (x-23/20)

theorem normal (t : ℝ) : φ t = gaussianPDFReal 0 1 t := by
  simp [φ,gaussianPDFReal,div_eq_mul_inv,mul_comm]

theorem φ_cont : Continuous φ := by unfold φ; fun_prop

theorem φ_order {x y : ℝ} (h : x^2 ≤ y^2) : φ y ≤ φ x :=
  div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)

theorem first : null f₁ := by
  apply null_of_increasing continuous_const
  · intro x _ y _ _
    exact le_rfl
  simp [contrast]

theorem second : null f₂ := by
  have hc (w : ℝ) : contrast f₂ w = 2 - 4*(φ w - φ (w-2)) := by
    unfold contrast f₂
    rw [add_sub_cancel_right,show w-1-1 = w-2 by ring]
    ring
  have ht : Continuous φ := φ_cont
  apply null_of_increasing (by unfold f₂; fun_prop)
  · intro x hx y hy hxy
    rw [hc,hc]
    have h₁ := φ_order (show x^2 ≤ y^2 by nlinarith [hx.1])
    have h₂ := φ_order (show (y-2)^2 ≤ (x-2)^2 by nlinarith [hy.2])
    linarith
  rw [hc]
  have h₁ : φ 0 ≤ 1/2 := by
    rw [φ,show -((0:ℝ)^2)/2 = 0 by norm_num,exp_zero]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by nlinarith [sq_sqrt (show 0 ≤ 2*π by positivity),pi_gt_three,sqrt_nonneg (2*π)])
  have h₂ : 0 ≤ φ (0-2) := by unfold φ; positivity
  linarith

theorem third : ¬ null f₃ := by
  apply alternative (a := 3/4) (b := 1) (by unfold f₃; fun_prop)
    (by norm_num) (by norm_num) (by norm_num)
  intro w hw
  unfold contrast f₃
  nlinarith [hw.1]

theorem fourth : ¬ null f₄ := by
  have ht := φ_cont
  apply alternative (a := 0) (b := 1/10) (by unfold f₄; fun_prop)
    (by norm_num) (by norm_num) (by norm_num)
  intro w hw
  have hm : exp (-((w-1-23/20)^2)/2) ≤ 1/4 := by
    have hl : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    rw [neg_div,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hh : 4 ≤ exp (1+1) := by rw [exp_add]; nlinarith
    exact hh.trans (exp_le_exp.mpr (by nlinarith [hw.2]))
  have hp : 49/50 ≤ exp (-((w+1-23/20)^2)/2) :=
    le_trans (by nlinarith [hw.1,hw.2]) (add_one_le_exp _)
  have hs : √(2*π) < 29/10 := by
    nlinarith [sq_sqrt (show 0 ≤ 2*π by positivity),pi_lt_four]
  have h : 1/4 < φ (w+1-23/20) - φ (w-1-23/20) := by
    rw [φ,φ,← sub_div,lt_div_iff₀ (by positivity)]
    linarith
  unfold contrast f₄
  linarith

theorem classification : null f₁ ∧ null f₂ ∧ ¬ null f₃ ∧ ¬ null f₄ :=
  ⟨first,second,third,fourth⟩

end Zhu
end AHT.Applications.Design
