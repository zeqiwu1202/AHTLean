import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Two integration-by-parts identities in the Slutsky example -/

open MeasureTheory Real
noncomputable section
namespace AHT.Examples.Slutsky

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  {v : V → ℝ}

def weight (l : V →L[ℝ] ℝ) (x : V) := exp (l x)

def derivative (v : V → ℝ) (u : V) (x : V) := fderiv ℝ v x u

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem cont (hv : ContDiff ℝ 1 v) (u : V) : Continuous (derivative v u) :=
  (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem compact_ibp {a b : V → ℝ} (u : V) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hc : HasCompactSupport b) :
    (∫ x, a x * derivative b u x ∂μ) = - ∫ x, derivative a u x * b x ∂μ := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cont ha u |>.mul hb.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((ha.continuous.mul (cont hb u)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ u).mul_left)
    ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => ha.differentiable one_ne_zero x) (fun x _ => hb.differentiable one_ne_zero x)

theorem integral_derivative (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (u : V) :
    (∫ x, derivative v u x ∂μ) = 0 := by
  have h := compact_ibp μ u (a := fun _ => 1) contDiff_const hv hc
  simpa [derivative] using h

theorem exp_integral (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (u : V) {δ : ℝ} (hd : 0 < δ) :
    (∫ x, exp (δ * v x) * derivative v u x ∂μ) = 0 := by
  let g (x : V) := exp (δ * v x) - 1
  have hg : ContDiff ℝ 1 g := ((contDiff_const.mul hv).exp).sub contDiff_const
  have hs : HasCompactSupport g := hc.comp_left (g := fun t => exp (δ * t) - 1) (by simp)
  have he (x : V) : derivative g u x = δ * (exp (δ * v x) * derivative v u x) := by
    have h := ((((hasFDerivAt_const (𝕜 := ℝ) δ x).mul
      (hv.differentiable one_ne_zero x).hasFDerivAt).exp).sub_const (1:ℝ)).fderiv
    unfold derivative
    rw [show fderiv ℝ g x = _ from h]
    simp only [Pi.mul_apply, smul_zero, add_zero, ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hz := integral_derivative μ hg hs u
  simp_rw [he, integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hd.ne'

/-- l(x) = x₂ − x₁ and u is the first coordinate vector. -/
theorem weight_integral (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (l : V →L[ℝ] ℝ) (u : V) (hl : l u = -1) :
    (∫ x, derivative (weight l * v) u x * v x ∂μ) =
      -(∫ x, weight l x * v x ^ 2 ∂μ) / 2 := by
  have hw : ContDiff ℝ 1 (weight l) := l.contDiff.exp
  have he (x : V) : derivative (weight l * v) u x * v x =
      (weight l * v) x * derivative v u x - weight l x * v x ^ 2 := by
    have h := (l.hasFDerivAt.exp.mul (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv
    unfold derivative weight
    rw [h]
    simp only [Pi.mul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hl]
    ring
  have hi : Integrable (fun x => (weight l * v) x * derivative v u x) μ :=
    ((hw.mul hv).continuous.mul (cont hv u)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ u).mul_left
  have hj : Integrable (fun x => weight l x * v x ^ 2) μ := by
    simp_rw [sq]
    exact (hw.continuous.mul (hv.continuous.mul hv.continuous)).integrable_of_hasCompactSupport
      (hc.mul_left.mul_left)
  have hz : (∫ x, (weight l * v) x * derivative v u x ∂μ) =
      - ∫ x, derivative (weight l * v) u x * v x ∂μ := compact_ibp μ u (hw.mul hv) hv hc
  simp_rw [he, integral_sub hi hj] at hz ⊢
  linarith

end AHT.Examples.Slutsky
