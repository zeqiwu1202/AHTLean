import AHT.Power.SeparableTail
import AHT.Core.Density
import Mathlib.Probability.Kernel.WithDensity

/-!
# The conditional kernel of the design

The measurable density in the common model produces a Markov kernel on
the state (X,W). Its composition-product with the state marginal is
exactly the joint law of the observations. The power calculations may
therefore use this representation without an extra distributional premise.
-/

namespace AHT.Design

noncomputable section

open MeasureTheory ProbabilityTheory Filter Power
open scoped ENNReal

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  (D : Design H X W Z)

def state (z : Z) := (D.x z,D.w z)

def observation (z : Z) := (D.state z,D.Y z)

theorem state_meas : Measurable D.state := D.x_meas.prodMk D.w_meas

theorem observation_meas : Measurable D.observation := D.state_meas.prodMk D.Y_meas

theorem power_score (h : H) (z : Z) :
    D.score h z = Power.score Prod.fst D.τ (D.eval h) (D.observation z) := by
  by_cases hz : D.Y z ≤ D.eval h (D.x z) <;>
    simp [Design.score, Design.below, Power.score, quantile, observation, state, hz]

namespace ConditionalDensity

variable {D} {μ : Measure Z} {B : ℝ} (F : D.ConditionalDensity μ B)

def densityNN (s : X × W) (t : ℝ) := ENNReal.ofReal (F.f (s.1,s.2,t))

theorem densityNN_meas : Measurable (Function.uncurry F.densityNN) :=
  (F.measurable.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))).ennreal_ofReal

def outcomeKernel := (Kernel.const (X × W) (volume : Measure ℝ)).withDensity F.densityNN

theorem kernel_apply (s : X × W) :
    F.outcomeKernel s = volume.withDensity (F.densityNN s) := by
  rw [outcomeKernel,Kernel.withDensity_apply _ F.densityNN_meas,Kernel.const_apply]

theorem kernel_event (s : X × W) (S : Set ℝ) :
    F.outcomeKernel s S = ENNReal.ofReal (∫ t in S, F.f (s.1,s.2,t)) := by
  rw [outcomeKernel,Kernel.withDensity_apply' _ F.densityNN_meas,Kernel.const_apply,
    ofReal_integral_eq_lintegral_ofReal (F.integrable _ _).integrableOn
      (.of_forall fun t => (F.bounds _ _ t).1)]
  rfl

instance kernel_markov : IsMarkovKernel F.outcomeKernel := by
  refine ⟨fun s => ⟨?_⟩⟩
  rw [F.kernel_event,Measure.restrict_univ,F.mass,ENNReal.ofReal_one]

theorem kernel_bounded : BoundedDensity F.outcomeKernel B :=
  fun s => ⟨F.densityNN s,F.kernel_apply s,.of_forall fun t =>
    ENNReal.ofReal_le_ofReal (F.bounds _ _ t).2⟩

variable [IsProbabilityMeasure μ]

theorem joint_law :
    μ.map D.observation = (μ.map D.state) ⊗ₘ F.outcomeKernel := by
  apply Measure.ext
  intro s hs
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  let T := (fun p : X × W × ℝ => ((p.1,p.2.1),p.2.2)) ⁻¹' s
  have ht : MeasurableSet T := hs.preimage
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have h0 := integral_congr_ae (F.conditional T ht)
  rw [integral_condExp D.xwInfo_le] at h0
  have he : ∫ z, ({z | (D.x z,D.w z,D.Y z) ∈ T}.indicator (fun _ => (1 : ℝ))) z ∂μ =
      μ.real (D.observation ⁻¹' s) := integral_indicator_one (hs.preimage D.observation_meas)
  rw [he] at h0
  have hJ : Integrable (s.indicator (1 : (X × W) × ℝ → ℝ))
      ((μ.map D.state) ⊗ₘ F.outcomeKernel) := (integrable_const _).indicator hs
  have ht' : StronglyMeasurable (fun x => ∫ y, s.indicator (1 : (X × W) × ℝ → ℝ)
      (x,y) ∂F.outcomeKernel x) :=
    StronglyMeasurable.integral_kernel_prod_right (measurable_one.indicator hs).stronglyMeasurable
  rw [Measure.map_apply D.observation_meas hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (D.observation ⁻¹' s) = ((μ.map D.state) ⊗ₘ F.outcomeKernel).real s
  rw [h0,← integral_indicator_one hs,Measure.integral_compProd hJ,
    integral_map D.state_meas.aemeasurable ht'.aestronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  let S := Prod.mk (D.state z) ⁻¹' s
  have hm : Measurable (Prod.mk (D.state z) : ℝ → (X × W) × ℝ) :=
    measurable_const.prodMk measurable_id
  change (∫ t in S, F.f (D.x z,D.w z,t)) =
    ∫ t, S.indicator (1 : ℝ → ℝ) t ∂F.outcomeKernel (D.state z)
  rw [integral_indicator_one (hs.preimage hm), Measure.real,F.kernel_event,
    ENNReal.toReal_ofReal (integral_nonneg fun t => (F.bounds _ _ t).1)]
  rfl

end ConditionalDensity
end
end AHT.Design
