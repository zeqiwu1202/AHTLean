import AHT.LowerBound.Randomization
import AHT.Core.Quantile
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Proposition A.1. A fresh draw replaces the entire observation. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound
namespace AHT.Common

variable {Z : Type*} [MeasurableSpace Z] {ω : ℝ}

structure Replacement (Z : Type*) [MeasurableSpace Z] (ω : ℝ) where
  tail : Measure Z
  prob : IsProbabilityMeasure tail
  weight : ω ∈ Set.Ioo (0:ℝ) 1

attribute [instance] Replacement.prob

namespace Replacement
variable (K : Replacement Z ω)

def noise : Measure (Bool × Z) :=
  ENNReal.ofReal ω • K.tail.map (Prod.mk true) +
  ENNReal.ofReal (1-ω) • K.tail.map (Prod.mk false)

theorem total : IsProbabilityMeasure K.noise := by
  constructor
  rw [noise,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Set.preimage_univ,Set.preimage_univ,measure_univ,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,← ENNReal.ofReal_add K.weight.1.le (sub_nonneg.mpr K.weight.2.le)]
  simp

def channel : Channel Z (Bool × Z) where
  noise := K.noise
  probability := K.total
  apply p := if p.2.1 then p.1 else p.2.2
  measurable := Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
    measurable_fst measurable_snd.snd

variable (μ : Measure Z) [IsProbabilityMeasure μ]
abbrev law := K.channel.law μ

theorem integral {f : Z → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂K.law μ = ω * (∫ z, f z ∂μ) + (1-ω) * ∫ z, f z ∂K.tail := by
  haveI (b : Bool) : IsProbabilityMeasure (K.tail.map (Prod.mk b)) :=
    Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
  have hi (ρ : Measure Z) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have he (z : Z) : (∫ u, f (K.channel.apply (z,u)) ∂K.channel.noise) =
      ω*f z + (1-ω)*(∫ y, f y ∂K.tail) := by
    let g (u : Bool × Z) := f (K.channel.apply (z,u))
    have hg : Measurable g := hf.comp (K.channel.measurable.comp measurable_prodMk_left)
    have hj (b : Bool) : Integrable g (K.tail.map (Prod.mk b)) :=
      Integrable.of_bound hg.aestronglyMeasurable C
        (.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb _)
    change (∫ u, g u ∂K.noise) = _
    rw [noise,integral_add_measure ((hj true).smul_measure ENNReal.ofReal_ne_top)
      ((hj false).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable,
      integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal K.weight.1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr K.weight.2.le)]
    simp [g,channel]
  rw [K.channel.integrate μ hf hb]
  simp_rw [he]
  rw [integral_add ((hi μ).const_mul _) (integrable_const _),integral_const_mul]
  simp

theorem mixture : K.law μ = ENNReal.ofReal ω • μ + ENNReal.ofReal (1-ω) • K.tail := by
  ext s hs
  have hi := K.integral μ (f := s.indicator (1 : Z → ℝ)) (measurable_const.indicator hs)
    (C := 1) (fun z => by by_cases h : z ∈ s <;> simp [h])
  simp only [integral_indicator_one hs,Measure.real] at hi
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness) |>.mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal K.weight.1.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr K.weight.2.le)]
  exact hi

theorem marginal {E : Type*} [MeasurableSpace E] {f : Z → E} (hf : Measurable f)
    (he : K.tail.map f = μ.map f) : (K.law μ).map f = μ.map f := by
  rw [K.mixture,Measure.map_add _ _ hf,Measure.map_smul,Measure.map_smul,he,
    ← add_smul,← ENNReal.ofReal_add K.weight.1.le (sub_nonneg.mpr K.weight.2.le)]
  simp

end Replacement
end AHT.Common
