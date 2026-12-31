import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The quantile function transports Lebesgue measure on [0,1].
An atomless target makes the quantile strictly increasing, so that
the transport also gives a measurable inverse on its image. -/
noncomputable section
open MeasureTheory Set Filter Function unitInterval
open scoped Topology
namespace AHT.Common.Support

namespace Quantile
variable (μ : Measure I)

def rank (x : I) := μ.real (Icc 0 x)

def point (t : I) := sSup {x : I | rank μ x < t}

theorem monotone : Monotone (point μ) := by
  intro a b h
  exact sSup_le_sSup (fun _ hx => lt_of_lt_of_le hx (show (a:ℝ) ≤ b from h))

variable [IsProbabilityMeasure μ]

theorem right (x : I) : ContinuousWithinAt (rank μ) (Ioi x) x := by
  have h := (ProbabilityTheory.cdf (μ.map Subtype.val)).right_continuous (x:ℝ)
  have e : rank μ = (ProbabilityTheory.cdf (μ.map Subtype.val)) ∘ Subtype.val :=
    funext fun x => (ProbabilityTheory.unitInterval.cdf_eq_real μ x).symm
  rw [e]
  exact (continuousWithinAt_Ioi_iff_Ici.mpr h).comp
    continuous_subtype_val.continuousWithinAt (fun _ hy => hy)

theorem point_le (t x : I) : point μ t ≤ x ↔ (t:ℝ) ≤ rank μ x := by
  rw [point,sSup_le_iff]
  constructor
  · intro h
    by_cases hx : x = 1
    · subst x
      simpa [rank,← unitInterval.univ_eq_Icc] using t.2.2
    haveI : NeBot (𝓝[>] x) := nhdsGT_neBot_of_exists_gt
      ⟨1,lt_of_le_of_ne (show x ≤ 1 from x.2.2) hx⟩
    refine ge_of_tendsto (right μ x) (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    exact le_of_not_gt (fun hn => (not_le_of_gt hy) (h y hn))
  intro ht y hy
  by_contra! hxy
  exact (not_le_of_gt hy) (ht.trans (measureReal_mono (Icc_subset_Icc_right hxy.le)))

theorem transport : MeasurePreserving (point μ) volume μ := by
  refine ⟨(monotone μ).measurable,Measure.ext_of_Iic _ _ fun x => ?_⟩
  let y : I := ⟨rank μ x,measureReal_nonneg,measureReal_le_one⟩
  have h : point μ ⁻¹' Iic x = Iic y := Set.ext (fun t => point_le μ t x)
  rw [Measure.map_apply (monotone μ).measurable measurableSet_Iic,h,unitInterval.volume_Iic]
  change ENNReal.ofReal (μ.real (Icc 0 x)) = _
  rw [ofReal_measureReal (measure_ne_top _ _)]
  congr 1
  ext t
  simp

theorem strict [NoAtoms μ] : StrictMono (point μ) := by
  intro x y h
  apply lt_of_le_of_ne (monotone μ h.le)
  intro he
  have hi : Icc x y ⊆ point μ ⁻¹' {point μ y} := by
    intro t ht
    exact le_antisymm (monotone μ ht.2) (he ▸ monotone μ ht.1)
  have hz : volume (point μ ⁻¹' {point μ y}) = 0 := by
    rw [← Measure.map_apply (monotone μ).measurable (measurableSet_singleton _),
      (transport μ).map_eq,measure_singleton]
  have hv := measure_mono_null hi hz
  rw [unitInterval.volume_Icc] at hv
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (show (x:ℝ) < y from h))).ne' hv

end Quantile
end AHT.Common.Support
