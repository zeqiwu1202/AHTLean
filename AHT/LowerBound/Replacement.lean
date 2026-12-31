import AHT.LowerBound.Randomization
import AHT.LowerBound.BoundaryLimit

/-! A common independent draw in two tails. The density integrates to τ
to the left of every admissible structural threshold. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound

structure Replacement (B τ r : ℝ) : Prop where
  bound : 0 < B
  level : τ ∈ Set.Ioo (0:ℝ) 1
  keep : r ∈ Set.Ioo (0:ℝ) 1

namespace Replacement
variable {B τ r : ℝ} (H : Replacement B τ r)

def low (B r : ℝ) := Set.Ico (-B-1/r) (-B)
def high (B r : ℝ) := Set.Ioc B (B+1/r)
def fresh (B τ r y : ℝ) := τ*r * (low B r).indicator 1 y +
    (1-τ)*r * (high B r).indicator 1 y

def draw (B τ r : ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (fresh B τ r y))

theorem intervals (B r : ℝ) :
    Integrable ((low B r).indicator (1:ℝ → ℝ)) volume ∧
    Integrable ((high B r).indicator (1:ℝ → ℝ)) volume :=
  ⟨(integrable_indicator_iff measurableSet_Ico).mpr
    ((integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Set.Ico_subset_Icc_self),
    (integrable_indicator_iff measurableSet_Ioc).mpr
    ((integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Set.Ioc_subset_Icc_self)⟩

theorem fresh_meas (B τ r : ℝ) : Measurable (fresh B τ r) :=
  (measurable_const.mul (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))

theorem fresh_integrable (B τ r : ℝ) : Integrable (fresh B τ r) volume :=
  ((intervals B r).1.const_mul _).add ((intervals B r).2.const_mul _)

include H

theorem fresh_bounds (y : ℝ) : fresh B τ r y ∈ Set.Icc 0 r := by
  obtain ⟨h₀,h₁⟩ := H.level
  obtain ⟨hr,_⟩ := H.keep
  by_cases hl : y ∈ low B r
  · have hh : y ∉ high B r := fun h => by linarith [hl.2,h.1,H.bound]
    simp only [fresh,Set.indicator_of_mem hl,Set.indicator_of_notMem hh,
      Pi.one_apply,mul_one,mul_zero,add_zero]
    exact ⟨by positivity,mul_le_of_le_one_left hr.le h₁.le⟩
  by_cases hh : y ∈ high B r
  · simp only [fresh,Set.indicator_of_mem hh,Set.indicator_of_notMem hl,
      Pi.one_apply,mul_one,mul_zero,zero_add]
    exact ⟨mul_nonneg (by linarith) hr.le,mul_le_of_le_one_left hr.le (by linarith)⟩
  simp [fresh,hl,hh,hr.le]

theorem fresh_total : ∫ y, fresh B τ r y = 1 := by
  have hr := H.keep.1
  obtain ⟨hl,hu⟩ := intervals B r
  unfold fresh
  rw [integral_add (hl.const_mul _) (hu.const_mul _),integral_const_mul,integral_const_mul,
    integral_indicator_one (show MeasurableSet (low B r) from measurableSet_Ico),
    integral_indicator_one (show MeasurableSet (high B r) from measurableSet_Ioc),
    low, high, Real.volume_real_Ico, Real.volume_real_Ioc,
    show -B-(-B-1/r) = 1/r by ring, show B+1/r-B = 1/r by ring,
    max_eq_left (by positivity : (0:ℝ) ≤ 1/r)]
  field_simp
  ring

theorem fresh_cdf {x : ℝ} (hx : |x| ≤ B) :
    ∫ y in Set.Iic x, fresh B τ r y = τ := by
  have hr := H.keep.1
  obtain ⟨hl,hu⟩ := intervals B r
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  have h₁ : Set.Iic x ∩ low B r = low B r :=
    Set.inter_eq_self_of_subset_right (fun _ hy => hy.2.le.trans ha)
  have h₂ : Set.Iic x ∩ high B r = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.2.1.not_ge (h.1.trans hb)
  unfold fresh
  rw [integral_add (hl.restrict.const_mul _) (hu.restrict.const_mul _),
    integral_const_mul,integral_const_mul,
    setIntegral_indicator (show MeasurableSet (low B r) from measurableSet_Ico),
    setIntegral_indicator (show MeasurableSet (high B r) from measurableSet_Ioc),h₁,h₂]
  simp only [setIntegral_const,smul_eq_mul,Pi.one_apply,mul_one,low,measureReal_empty,
    mul_zero,add_zero,Real.volume_real_Ico,show -B-(-B-1/r) = 1/r by ring,
    max_eq_left (by positivity : (0:ℝ) ≤ 1/r)]
  field_simp

theorem draw_mass {A : Set ℝ} (hA : MeasurableSet A) :
    (draw B τ r).real A = ∫ y in A, fresh B τ r y := by
  rw [Measure.real_def,draw,withDensity_apply _ hA,← ofReal_integral_eq_lintegral_ofReal
    (fresh_integrable B τ r).restrict (Filter.Eventually.of_forall fun y => (H.fresh_bounds y).1),
    ENNReal.toReal_ofReal (integral_nonneg fun y => (H.fresh_bounds y).1)]

theorem draw_probability : IsProbabilityMeasure (draw B τ r) := by
  constructor
  rw [draw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (fresh_integrable B τ r)
      (Filter.Eventually.of_forall fun y => (H.fresh_bounds y).1),H.fresh_total,ENNReal.ofReal_one]

omit H in
def noise (B τ r : ℝ) : Measure (Bool × ℝ) :=
  ENNReal.ofReal r • Measure.dirac (true,0) +
    ENNReal.ofReal (1-r) • (draw B τ r).map (Prod.mk false)

theorem noise_probability : IsProbabilityMeasure (noise B τ r) := by
  haveI := H.draw_probability
  constructor
  rw [noise,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ,Set.preimage_univ,
    measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add H.keep.1.le (sub_nonneg.mpr H.keep.2.le)]
  simp

theorem noise_integral {f : Bool × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂noise B τ r = r * f (true,0) +
      (1-r) * ∫ y, f (false,y) ∂draw B τ r := by
  haveI := H.draw_probability
  haveI : IsProbabilityMeasure ((draw B τ r).map (Prod.mk false)) :=
    Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
  have hi (ρ : Measure (Bool × ℝ)) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  rw [noise,integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal H.keep.1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr H.keep.2.le)]
  rfl

omit H in
theorem choose {density radius C : ℝ} (hd : 0 < density) (hr : 0 < radius) (hc : 1 ≤ C) :
    ∃ r : ℝ, r ∈ Set.Ioo (0:ℝ) 1 ∧ r * (C+1) ≤ density ∧ r*C ≤ radius := by
  have h := zero_lt_one.trans_le hc
  let r := min (1/2) (min (density/(C+1)) (radius/C))
  refine ⟨r,⟨by unfold r; positivity,lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _)),
    (le_div_iff₀ h).mp ((min_le_right _ _).trans (min_le_right _ _))⟩

end Replacement
end AHT.LowerBound
