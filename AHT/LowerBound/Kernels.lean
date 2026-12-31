import AHT.LowerBound.Distance
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
open ProbabilityTheory
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Bump Design Response

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Grid
variable (G : Grid d J)

theorem b_continuous (j : Fin J) : Continuous (G.b j) :=
  (local_smooth _ _).continuous

theorem u_continuous (j : Option (Fin J)) : Continuous (G.u j) :=
  (localOdd_smooth _ _ _ _).continuous

theorem design_measurable {A : Placement J X} (hA : Balanced A μ) (ν : ℝ) :
    Measurable (fun z : Point d × X => G.design A.toRegions ν z.2 z.1) := by
  have hi {U : Set X} (hu : MeasurableSet U) : Measurable (ind U) :=
    measurable_const.indicator hu
  have hb (j : Fin J) : Continuous (contrast G.b j) :=
    (continuous_const.mul (G.b_continuous j)).sub
      (continuous_finsetSum _ (fun k _ => G.b_continuous k))
  have h₁ : Measurable (fun z : Point d × X =>
      ∑ j, ind (A.E j) z.2 * contrast G.b j z.1) :=
    univ.measurable_fun_sum fun j _ =>
      ((hi (hA.measurable j)).comp measurable_snd).mul ((hb j).measurable.comp measurable_fst)
  have h₂ : Measurable (fun z : Point d × X =>
      ∑ j, diff A.toRegions j z.2 * G.u (some j) z.1) :=
    univ.measurable_fun_sum fun j _ =>
      (((hi (hA.first j)).sub (hi (hA.second j))).comp measurable_snd).mul
        ((G.u_continuous (some j)).measurable.comp measurable_fst)
  exact (measurable_const.add (measurable_const.mul h₁)).add (measurable_const.mul h₂)

theorem cap_continuous (ν : ℝ) : Continuous (G.capSlope ν) :=
  continuous_const.mul (continuous_finsetSum _ (fun j _ => G.u_continuous (some j)))

theorem rem_continuous : Continuous G.remSlope :=
  continuous_const.mul (G.u_continuous _)

theorem eval_continuous (ν : ℝ) (q : Separation.Coeff J) : Continuous (G.evaluate ν q) := by
  have h (j : Fin J) : Continuous (contrast G.b j) :=
    (continuous_const.mul (G.b_continuous j)).sub
      (continuous_finsetSum _ (fun k _ => G.b_continuous k))
  have hm (j : Fin J) : Continuous (fun w => G.multiplier ν w j) :=
    (continuous_const.add (continuous_const.mul (h j))).add
      (continuous_const.mul (G.u_continuous (some j)))
  have hs : Continuous (fun w => ∑ j, q.a j * G.multiplier ν w j) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (hm j))
  exact ((hs.add continuous_const).add (continuous_const.mul (G.cap_continuous ν))).add
    (continuous_const.mul G.rem_continuous)

end Grid

namespace Model
variable (P : Model d J μ)

private def shape (K M : ℝ) (a : Fin 7 → ℝ) (y : ℝ) : ℝ :=
  a 2 * clipped 0 K (y - a 0) + a 3 * (y - a 0) +
    a 4 * cap (a 1) M (y - a 0) * a 5 + a 4 * excess (a 1) M (y - a 0) * a 6

private def θ (z : Point d × X) : Fin 7 → ℝ := ![
  P.h₀ z.2, P.t z.2, ∑ j, ind (P.A.E₁ j) z.2,
  ind (P.A.aux ∪ P.A.geo) z.2, ind P.A.geo z.2,
  P.G.capSlope P.ν z.1, P.G.remSlope z.1]

private theorem θ_measurable : Measurable P.θ := by
  have hi {U : Set X} (hu : MeasurableSet U) : Measurable (ind U) :=
    measurable_const.indicator hu
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact P.h₀_meas.comp measurable_snd
  · exact P.t_meas.comp measurable_snd
  · exact univ.measurable_fun_sum fun j _ => (hi (P.balanced.first j)).comp measurable_snd
  · exact (hi (P.balanced.aux.union P.balanced.geo)).comp measurable_snd
  · exact (hi P.balanced.geo).comp measurable_snd
  · exact (P.G.cap_continuous P.ν).measurable.comp measurable_fst
  · exact P.G.rem_continuous.measurable.comp measurable_fst

private theorem shape_continuous (K M : ℝ) : Continuous (Function.uncurry (shape K M)) := by
  unfold Function.uncurry shape clipped cap excess
  fun_prop

private theorem shape_eq (z : Point d × X) : P.H z.2 z.1 = shape P.K P.M (P.θ z) := by
  have he (U : Set X) (g : X → ℝ) : U.indicator g z.2 = ind U z.2 * g z.2 := by
    by_cases hz : z.2 ∈ U <;> simp [ind, hz]
  funext y
  unfold H Grid.branch Grid.threshold Grid.pointCoeff
  change _ = (∑ j, ind (P.A.E₁ j) z.2) * clipped 0 P.K (y - P.h₀ z.2) +
    ind (P.A.aux ∪ P.A.geo) z.2 * (y - P.h₀ z.2) +
    ind P.A.geo z.2 * cap (P.t z.2) P.M (y - P.h₀ z.2) * P.G.capSlope P.ν z.1 +
    ind P.A.geo z.2 * excess (P.t z.2) P.M (y - P.h₀ z.2) * P.G.remSlope z.1
  simp only [he, sum_mul]

theorem H_measurable (y : ℝ) : Measurable (fun z : Point d × X => P.H z.2 z.1 y) := by
  simp only [shape_eq]
  exact (shape_continuous P.K P.M).measurable.comp
    (P.θ_measurable.prodMk (measurable_const (a := y)))

theorem derivative_measurable :
    Measurable (fun z : (Point d × X) × ℝ => deriv (P.H z.1.2 z.1.1) z.2) := by
  simp only [shape_eq]
  exact (measurable_deriv_with_param (shape_continuous P.K P.M)).comp
    ((P.θ_measurable.comp measurable_fst).prodMk measurable_snd)

variable [IsProbabilityMeasure μ] {h : X → ℝ}

theorem avg_measurable (hh : P.Candidate h) : Measurable (P.avg h) := by
  rw [show P.avg h = P.G.evaluate P.ν (P.coeff h) from funext (P.avg_eq hh)]
  exact (P.G.eval_continuous _ _).measurable

theorem f_measurable (hh : P.Candidate h) :
    Measurable (fun z : (Point d × X) × ℝ => P.f h z.1.2 z.1.1 z.2) := by
  have hm (y : ℝ) : Measurable (fun z : Point d × X =>
      cdf (P.H z.2 z.1) P.τ P.c (P.avg h z.1) y) :=
    measurable_const.add (measurable_const.mul
      ((P.H_measurable y).sub ((P.avg_measurable hh).comp measurable_fst)))
  have hi {U : Set ℝ} (hu : MeasurableSet U) :
      Measurable (fun z : (Point d × X) × ℝ => U.indicator (1 : ℝ → ℝ) z.2) :=
    (measurable_const.indicator hu).comp measurable_snd
  have hd : Measurable (fun z : (Point d × X) × ℝ =>
      (Set.Icc (-P.B) P.B).indicator (deriv (P.H z.1.2 z.1.1)) z.2) := by
    have h' := P.derivative_measurable.indicator
      (measurableSet_Icc (a := -P.B) (b := P.B) |>.preimage measurable_snd)
    exact h'
  exact (measurable_const.mul hd).add ((((hm _).comp measurable_fst).mul
    (hi (U := left P.B) measurableSet_Icc)).add
      ((measurable_const.sub ((hm _).comp measurable_fst)).mul
        (hi (U := right P.B) measurableSet_Icc)))


def xKernel : Kernel (Point d) X :=
  (Kernel.const _ μ).withDensity (fun w x => ENNReal.ofReal (P.G.design P.A.toRegions P.ν x w))

theorem xKernel_apply (w : Point d) : P.xKernel w = P.xLaw w := by
  unfold xKernel
  rw [Kernel.withDensity_apply _ (P.G.design_measurable P.balanced P.ν).ennreal_ofReal,
    Kernel.const_apply]
  rfl

instance : IsMarkovKernel P.xKernel where
  isProbabilityMeasure w := by rw [P.xKernel_apply]; infer_instance

def yKernel (h : X → ℝ) : Kernel (Point d × X) ℝ :=
  (Kernel.const _ volume).withDensity (fun z y => ENNReal.ofReal (P.f h z.2 z.1 y))

theorem yKernel_apply (hh : P.Candidate h) (w : Point d) (x : X) :
    P.yKernel h (w,x) = volume.withDensity (fun y => ENNReal.ofReal (P.f h x w y)) := by
  unfold yKernel
  rw [Kernel.withDensity_apply _ (P.f_measurable hh).ennreal_ofReal, Kernel.const_apply]

theorem yKernel_markov (hh : P.Candidate h) : IsMarkovKernel (P.yKernel h) := by
  constructor
  rintro ⟨w,x⟩
  constructor
  rw [P.yKernel_apply hh, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (P.response_probability h x w).1
      (Filter.Eventually.of_forall (fun y => (P.response_bounds hh x w y).1)),
    (P.response_probability h x w).2, ENNReal.ofReal_one]

theorem yKernel_cdf (hh : P.Candidate h) (w : Point d) (x : X) (y : ℝ) :
    (P.yKernel h (w,x)).real (Set.Iic y) = ∫ z in Set.Iic y, P.f h x w z := by
  have hn (z : ℝ) := (P.response_bounds hh x w z).1
  rw [Measure.real_def, P.yKernel_apply hh, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (P.response_probability h x w).1.restrict
      (Filter.Eventually.of_forall hn), ENNReal.toReal_ofReal (integral_nonneg hn)]

def conditional (h : X → ℝ) : Kernel (Point d) (X × ℝ) :=
  P.xKernel ⊗ₖ P.yKernel h

theorem conditional_markov (hh : P.Candidate h) : IsMarkovKernel (P.conditional h) := by
  haveI := P.yKernel_markov hh
  unfold conditional
  infer_instance

def joint (h : X → ℝ) : Measure (Point d × (X × ℝ)) := P.G.law ⊗ₘ P.conditional h

theorem joint_probability (hh : P.Candidate h) : IsProbabilityMeasure (P.joint h) := by
  haveI := P.conditional_markov hh
  unfold joint
  infer_instance

theorem joint_W (hh : P.Candidate h) : (P.joint h).fst = P.G.law := by
  haveI := P.conditional_markov hh
  exact Measure.fst_compProd _ _

theorem conditional_X (hh : P.Candidate h) (w : Point d) :
    (P.conditional h w).fst = P.xLaw w := by
  haveI := P.yKernel_markov hh
  classical
  ext U hU
  rw [Measure.fst_apply hU, conditional, Kernel.compProd_apply (hU.preimage measurable_fst)]
  have he (x : X) : Prod.mk x ⁻¹' (Prod.fst ⁻¹' U : Set (X × ℝ)) =
      if x ∈ U then Set.univ else ∅ := by
    ext z
    by_cases hx : x ∈ U <;> simp [hx]
  simp only [he, P.xKernel_apply]
  have hl (x : X) : (P.yKernel h (w,x)) (if x ∈ U then Set.univ else ∅) = U.indicator 1 x := by
    by_cases hx : x ∈ U <;> simp [hx]
  simp only [hl, lintegral_indicator hU, lintegral_const, Measure.restrict_apply_univ, Pi.one_apply,
    one_mul]

def score (φ : X → ℝ) (z : X × ℝ) : ℝ :=
  {u : X × ℝ | u.2 ≤ φ u.1}.indicator 1 z - P.τ

omit [IsProbabilityMeasure μ] in
theorem score_integrable {φ : X → ℝ} (hφ : P.Candidate φ)
    (ρ : Measure (X × ℝ)) [IsFiniteMeasure ρ] : Integrable (P.score φ) ρ :=
  ((integrable_const (1 : ℝ)).indicator
    (measurableSet_le measurable_snd (hφ.1.comp measurable_fst))).sub (integrable_const _)

theorem score_mean {φ : X → ℝ} (hh : P.Candidate h) (hφ : P.Candidate φ)
    (w : Point d) : ∫ z, P.score φ z ∂P.conditional h w = P.moment h φ w := by
  haveI := P.yKernel_markov hh
  haveI := P.conditional_markov hh
  have hi := P.score_integrable hφ (P.conditional h w)
  have he := ProbabilityTheory.integral_compProd (κ := P.xKernel) (η := P.yKernel h)
    (a := w) hi
  rw [conditional, he, P.xKernel_apply]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hscore : (fun y => P.score φ (x,y)) =
      (fun y => (Set.Iic (φ x)).indicator (1 : ℝ → ℝ) y - P.τ) := by
    funext y
    by_cases hy : y ≤ φ x <;> simp [score, hy]
  simp only [hscore]
  have hi' : Integrable ((Set.Iic (φ x)).indicator (1 : ℝ → ℝ)) (P.yKernel h (w,x)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [integral_sub hi' (integrable_const _), integral_indicator_one measurableSet_Iic, P.yKernel_cdf hh]
  simp

theorem npqiv_conditional (hh : P.Candidate h) (w : Point d) :
    ∫ z, P.score h z ∂P.conditional h w = 0 := by
  rw [P.score_mean hh hh, P.npqiv hh]


theorem joint_X (hh : P.Candidate h) : (P.joint h).snd.fst = μ := by
  haveI := P.conditional_markov hh
  ext U hU
  rw [Measure.fst_apply hU, joint, Measure.snd_compProd,
    Measure.bind_apply (hU.preimage measurable_fst) (P.conditional h).measurable.aemeasurable]
  have he (w : Point d) : (P.conditional h w) (Prod.fst ⁻¹' U) =
      ∫⁻ x in U, ENNReal.ofReal (P.G.design P.A.toRegions P.ν x w) ∂μ := by
    rw [← Measure.fst_apply hU, P.conditional_X hh, xLaw, Grid.xLaw, withDensity_apply _ hU]
  simp only [he]
  rw [lintegral_lintegral_swap
    (f := fun w x => ENNReal.ofReal (P.G.design P.A.toRegions P.ν x w))
    (P.G.design_measurable P.balanced P.ν).ennreal_ofReal.aemeasurable]
  have hi (x : X) : (∫⁻ w, ENNReal.ofReal (P.G.design P.A.toRegions P.ν x w) ∂P.G.law) = 1 := by
    have h := P.G.design_integral P.A.toRegions P.ν x
    have hint : Integrable (fun w => P.G.design P.A.toRegions P.ν x w) P.G.law := by
      by_contra h'
      rw [integral_undef h'] at h
      exact zero_ne_one h
    have hn (w : Point d) : 0 ≤ P.G.design P.A.toRegions P.ν x w :=
      (by norm_num : (0:ℝ) ≤ 7/8).trans (P.G.design_pos _ P.ν₀.le P.ν₁ x w)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hn),
      h, ENNReal.ofReal_one]
  simp only [hi, setLIntegral_const, one_mul]

end Model
end AHT.LowerBound
