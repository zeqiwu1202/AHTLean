import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Variances and covariance from a shared taste or cost component. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Market
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z E F : Ω → ℝ} {r : ℝ}

theorem shared_component (hZ : MemLp Z 2 μ) (hE : MemLp E 2 μ) (hF : MemLp F 2 μ)
    (he : IndepFun Z E μ) (hf : IndepFun Z F μ) (h : IndepFun E F μ) (c : ℝ) :
    cov[Z + (fun x => c*E x), Z + (fun x => c*F x); μ] = Var[Z; μ] := by
  rw [covariance_add_left hZ (hE.const_mul c) (hZ.add (hF.const_mul c)),
    covariance_add_right hZ hZ (hF.const_mul c),
    covariance_add_right (hE.const_mul c) hZ (hF.const_mul c),covariance_self hZ.aemeasurable,
    covariance_const_mul_right,covariance_const_mul_left,covariance_const_mul_left,
    covariance_const_mul_right,he.symm.covariance_eq_zero hE hZ,hf.covariance_eq_zero hZ hF,
    h.covariance_eq_zero hE hF]
  ring

theorem marginal_variance (hZ : MemLp Z 2 μ) (hE : MemLp E 2 μ) (h : IndepFun Z E μ)
    (hg : Var[E; μ] = π^2/6) :
    Var[Z + (fun x => (1-r)*E x); μ] = π^2/6 ↔ Var[Z; μ] = π^2*r*(2-r)/6 := by
  rw [variance_add hZ (hE.const_mul _),variance_const_mul,covariance_const_mul_right,
    h.covariance_eq_zero hZ hE,hg]
  constructor <;> intro ht <;> linarith

theorem same_segment (hZ : MemLp Z 2 μ) (hE : MemLp E 2 μ) (hF : MemLp F 2 μ)
    (he : IndepFun Z E μ) (hf : IndepFun Z F μ) (h : IndepFun E F μ)
    (hE' : Var[E; μ] = π^2/6) (hF' : Var[F; μ] = π^2/6)
    (hz : Var[Z; μ] = π^2*r*(2-r)/6) :
    cov[Z + (fun x => (1-r)*E x), Z + (fun x => (1-r)*F x); μ] /
      (√(Var[Z + (fun x => (1-r)*E x); μ]) * √(Var[Z + (fun x => (1-r)*F x); μ])) =
      r*(2-r) := by
  rw [shared_component hZ hE hF he hf h,hz,(marginal_variance hZ hE he hE').mpr hz,
    (marginal_variance hZ hF hf hF').mpr hz,mul_self_sqrt (by positivity)]
  field_simp

theorem cost_covariance (hZ : MemLp Z 2 μ) (hE : MemLp E 2 μ) (hF : MemLp F 2 μ)
    (he : IndepFun Z E μ) (hf : IndepFun Z F μ) (h : IndepFun E F μ)
    (hz : 0 < Var[Z; μ]) : 0 < cov[Z+E,Z+F; μ] := by
  have hh := shared_component hZ hE hF he hf h 1
  simpa only [one_mul] using hz.trans_eq hh.symm

end Market
end AHT.Applications.Design
