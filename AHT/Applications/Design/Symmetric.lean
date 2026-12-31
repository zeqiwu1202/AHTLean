import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A conditional median calculation for the demand designs.
The second variable is independent of the first in each conditional law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

def Reflected (μ : Measure ℝ) :=
  ∀ f : ℝ → ℝ, (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ

def hit (x t : ℝ) := if x ≤ t then (1:ℝ) else 0

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]

theorem hit_cdf (μ : Measure ℝ) (t : ℝ) :
    (∫ x, hit x t ∂μ) = μ.real (Iic t) := by
  simpa only [indicator,mem_Iic,smul_eq_mul,mul_one,hit] using
    (integral_indicator_const (μ := μ) (1:ℝ) measurableSet_Iic (s := Iic t))

theorem hit_neg [NoAtoms μ] (hμ : Reflected μ) (t : ℝ) :
    (∫ x, hit x (-t) ∂μ) = 1 - ∫ x, hit x t ∂μ := by
  rw [← hμ (fun x => hit x (-t)),hit_cdf μ t]
  have he : (fun x => hit (-x) (-t)) = (Ici t).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [hit,indicator]
  rw [he,integral_indicator_const _ measurableSet_Ici,smul_eq_mul,mul_one,
    ← measureReal_congr Ioi_ae_eq_Ici,← compl_Iic,measureReal_compl measurableSet_Iic]
  simp

theorem normal_reflected (v : ℝ≥0) : Reflected (gaussianReal 0 v) := by
  intro f
  have h : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩
  exact h.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

variable [IsFiniteMeasure ν]

theorem hit_integrable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (Function.uncurry fun x y => hit x (g y)) (μ.prod ν) := by
  have h : MeasurableSet {z : ℝ × ℝ | z.1 ≤ g z.2} :=
    measurableSet_le measurable_fst (hg.comp measurable_snd)
  exact (integrable_const (μ := μ.prod ν) (1:ℝ)).indicator h

theorem hit_half [NoAtoms μ] (hμ : Reflected μ) {g : ℝ → ℝ} (hg : Measurable g)
    (hr : ∀ f : ℝ → ℝ, (∫ y, f (-g y) ∂ν) = ∫ y, f (g y) ∂ν) :
    (∫ x, ∫ y, hit x (g y) ∂ν ∂μ) = ν.real univ / 2 := by
  have hi := hit_integrable μ ν hg
  rw [integral_integral_swap hi]
  have h := hr (fun t => ∫ x, hit x t ∂μ)
  simp only [hit_neg hμ] at h
  have ht : Integrable (fun y => ∫ x, hit x (g y) ∂μ) ν := hi.integral_prod_right
  rw [integral_sub (integrable_const _) ht,integral_const,
    smul_eq_mul,mul_one] at h
  linarith

end AHT.Applications.Design
