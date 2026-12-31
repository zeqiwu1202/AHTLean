import AHT.Consequences.Path
import AHT.Consequences.L2Dominated
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # L² directional derivative of the conditional quantile moment -/

namespace AHT.Consequences.Drift
noncomputable section

open MeasureTheory Filter Topology

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} {B : ℝ}
    (F : D.ConditionalDensity μ B) (h : H) (Δ : Lp ℝ 2 (μ.map D.x))

def increment (t : ℝ) (z : Z) := Δ (D.x z) * avg F h Δ t z

theorem direction_mem (D : Design H X W Z) (Δ : Lp ℝ 2 (μ.map D.x)) :
    MemLp (Δ ∘ D.x) 2 μ :=
  (Lp.memLp Δ).comp_measurePreserving ⟨D.x_meas,rfl⟩

theorem increment_le (t : ℝ) (z : Z) :
    |increment F h Δ t z| ≤ B * ‖Δ (D.x z)‖ := by
  obtain ⟨h₁,h₂⟩ := avg_bound F h Δ t z
  rw [increment,abs_mul,abs_of_nonneg h₁,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)

theorem increment_mem (t : ℝ) : MemLp (increment F h Δ t) 2 μ := by
  refine (direction_mem D Δ).of_le_mul (c := B)
    ((direction_mem D Δ).aestronglyMeasurable.mul (avg_measurable F h Δ t).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact increment_le F h Δ t z

def lift (t : ℝ) := (increment_mem F h Δ t).toLp _

theorem lift_continuous (hc : Regular F h) :
    ContinuousAt (lift F h Δ) 0 := by
  refine dominated (increment_mem F h Δ) ((direction_mem D Δ).norm.const_mul B)
    (increment_le F h Δ) ?_
  filter_upwards [avg_continuous F h Δ hc] with z hz
  exact continuousAt_const.mul hz

variable [IsProbabilityMeasure μ]

def drift := given D.info_le (lift F h Δ 0)

omit [IsProbabilityMeasure μ] in
theorem lift_zero : ⇑(lift F h Δ 0) =ᵐ[μ] (Δ ∘ D.x) * atSolution F h := by
  refine (increment_mem F h Δ 0).coeFn_toLp.trans ?_
  exact .of_forall fun z => by rw [increment,avg_zero]; rfl

theorem drift_ae :
    ⇑(drift F h Δ) =ᵐ[μ] μ[(Δ ∘ D.x) * atSolution F h | D.info] := by
  refine (given_ae D.info_le (increment_mem F h Δ 0)).trans ?_
  exact condExp_congr_ae (.of_forall fun z => by rw [increment,avg_zero]; rfl)

theorem start (D : Design H X W Z) (h : H) (Δ : Lp ℝ 2 (μ.map D.x)) :
    (line D h Δ).moment μ 0 = D.moment μ h := by
  have he : (line D h Δ).score 0 = D.score h := by
    ext z
    simp [Design.score,Design.below,line]
  refine Lp.ext (((line D h Δ).moment_ae μ 0).trans ?_)
  rw [he]
  exact (D.moment_ae μ h).symm

theorem path_difference (t : ℝ) :
    (line D h Δ).moment μ t - (line D h Δ).moment μ 0 =
      t • given D.info_le (lift F h Δ t) := by
  have he : (density F h Δ).weightedDifference 0 t = t • increment F h Δ t := by
    ext z
    rw [Design.ConditionalDensity.weightedDifference,Pi.smul_apply,smul_eq_mul,increment]
    change avg F h Δ t z * (D.eval h (D.x z) + t * Δ (D.x z) -
      (D.eval h (D.x z) + 0 * Δ (D.x z))) = _
    ring
  rw [(density F h Δ).secant_difference]
  apply Lp.ext
  refine (((density F h Δ).weighted_mem 0 t).condExp (m := D.info)).coeFn_toLp.trans ?_
  rw [he]
  refine (condExp_smul t _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [given_ae D.info_le (increment_mem F h Δ t)] with z hz
  exact congrArg (t • ·) hz.symm

/-- Strong derivative of the moment in the direction Δ. It exists even
if h is not a solution. At a solution the initial moment vanishes. -/
theorem gateaux (hc : Regular F h) :
    HasDerivAt (fun t : ℝ => (line D h Δ).moment μ t) (drift F h Δ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := (given (μ := μ) D.info_le).continuous.continuousAt.comp
    (lift_continuous F h Δ hc)
  refine (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add,path_difference F,inv_smul_smul₀ (show t ≠ 0 from ht)]
  rfl

end
end AHT.Consequences.Drift
