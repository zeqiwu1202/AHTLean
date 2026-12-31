import AHT.Examples.Weak
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smooth the structural function inside the domain. The derivative
of each smooth approximation is the mollified weak derivative. -/

open MeasureTheory ContinuousLinearMap Metric
open scoped Convolution
noncomputable section
namespace AHT.Examples.Weak
open Slutsky

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]
  {D : Set V} {x u : V} {f g a : V → ℝ} {M : ℝ}

def mollify (μ : Measure V) (b : ContDiffBump (0 : V)) (f : V → ℝ) :=
  b.normed μ ⋆[lsmul ℝ ℝ,μ] f

theorem regular (b : ContDiffBump (0 : V)) (hf : Continuous f) :
    ContDiff ℝ 1 (mollify μ b f) := by
  exact b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (b.contDiff_normed (n := 1)) hf.locallyIntegrable

theorem bound (b : ContDiffBump (0 : V)) (hf : ∀ x, |f x| ≤ M) (x : V) :
    ‖mollify μ b f x‖ ≤ M := by
  have hi := (b.contDiff_normed (n := 1) (μ := μ)).continuous.integrable_of_hasCompactSupport
    (μ := μ) b.hasCompactSupport_normed
  rw [mollify,convolution_eq_swap]
  have him : Integrable (fun t => b.normed μ (x-t) * M) μ :=
    (hi.comp_sub_left x).mul_const M
  refine (norm_integral_le_of_norm_le him (Filter.Eventually.of_forall ?_)).trans ?_
  · intro t
    simp only [lsmul_apply,smul_eq_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg
      (b.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (hf _) (b.nonneg_normed _)
  rw [integral_mul_const,integral_sub_left_eq_self,b.integral_normed,one_mul]

theorem mollify_derivative (b : ContDiffBump (0 : V))
    (hf : Continuous f) (h : Weak μ D u f g) (hx : closedBall x b.rOut ⊆ D) :
    derivative (mollify μ b f) u x = mollify μ b g x := by
  let v := b.normed μ
  have hv : ContDiff ℝ 1 v := b.contDiff_normed (n := 1)
  have hc : HasCompactSupport v := b.hasCompactSupport_normed
  have hd := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hv
    (hf.locallyIntegrable (μ := μ)) x
  have hi := ((hc.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL V)
    (hv.continuous_fderiv one_ne_zero) (hf.locallyIntegrable (μ := μ)) x).integrable_swap
  let a (y : V) := v (x-y)
  have ha : ContDiff ℝ 1 a := hv.comp (contDiff_const.sub contDiff_id)
  have hs : tsupport a ⊆ D := by
    apply Set.Subset.trans _ hx
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : x-y ∈ Function.support (b.normed μ) := hy
    rw [b.support_normed_eq,mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at hy'
    exact hy'.le
  have he := ibp h ha (hc.comp_homeomorph (Homeomorph.subLeft x)) hs
  have hder (y : V) : derivative a u y = -derivative v u (x-y) := by
    have hh := ((hv.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y))).fderiv
    unfold derivative
    change fderiv ℝ (v ∘ HSub.hSub x) y u = _
    rw [hh]
    simp
  simp only [hder,neg_mul,integral_neg,neg_neg] at he
  unfold derivative mollify
  rw [hd.fderiv,convolution_eq_swap,integral_apply hi,convolution_eq_swap]
  exact he.symm

theorem dual (b : ContDiffBump (0 : V)) (ha : Continuous a)
    (hb : ∀ x, ‖a x‖ ≤ M) (hg : Integrable g μ) :
    (∫ x, a x * mollify μ b g x ∂μ) = ∫ y, mollify μ b a y * g y ∂μ := by
  have hi := (b.contDiff_normed (n := 1) (μ := μ)).continuous.integrable_of_hasCompactSupport
    (μ := μ) b.hasCompactSupport_normed
  have hj := (hg.convolution_integrand (lsmul ℝ ℝ) hi).bdd_mul
    (ha.comp (continuous_fst (Y := V))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hb p.1)
  have he := integral_integral_swap
    (f := fun x y => a x * (g y * b.normed μ (x-y))) hj
  simp only [mollify,convolution_eq_swap,lsmul_apply,smul_eq_mul,← integral_const_mul,
    ← integral_mul_const]
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    ring
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [← neg_sub x y,b.normed_neg]
  ring

end AHT.Examples.Weak
