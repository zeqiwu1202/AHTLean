import AHT.Applications.Design.Symmetric

/-! Monardo simulation. The sum of the two independent uniform
disturbances is atomless and symmetric, with positive mass in every
neighborhood of every interior point of the quality support. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Market

def component := (2:ℝ≥0∞) • volume.restrict (Icc (-(1/4:ℝ)) (1/4))

instance : IsProbabilityMeasure component where
  measure_univ := by
    rw [component,Measure.smul_apply,Measure.restrict_apply_univ,volume_Icc,smul_eq_mul,
      ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    norm_num

instance : NoAtoms component where
  measure_singleton x := by simp [component]

theorem component_symm : MeasurePreserving Neg.neg component component := by
  have hv : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have h := hv.restrict_preimage (measurableSet_Icc (a := -(1/4:ℝ)) (b := 1/4))
  have he : Neg.neg ⁻¹' Icc (-(1/4:ℝ)) (1/4) = Icc (-(1/4:ℝ)) (1/4) := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [he] at h
  exact h.smul_measure (2:ℝ≥0∞)

def total (z : ℝ × ℝ) := z.1 + z.2

theorem total_meas : Measurable total := measurable_fst.add measurable_snd

def quality := (component.prod component).map total

instance : IsProbabilityMeasure quality :=
  Measure.isProbabilityMeasure_map total_meas.aemeasurable

instance : NoAtoms quality where
  measure_singleton x := by
    rw [quality,Measure.map_apply total_meas (measurableSet_singleton _),
      Measure.prod_apply (total_meas (measurableSet_singleton _))]
    have he (y : ℝ) : (fun z => (y,z)) ⁻¹' (total ⁻¹' {x}) = {x-y} := by
      ext z
      simp only [mem_preimage,mem_singleton_iff,total]
      constructor <;> intro h <;> linarith
    simp only [he,measure_singleton,lintegral_zero]

theorem quality_symm : Reflected quality := by
  have h : MeasurePreserving Neg.neg quality quality := by
    refine ⟨measurable_neg,?_⟩
    rw [quality,Measure.map_map measurable_neg total_meas]
    have he : Neg.neg ∘ total = total ∘ (Prod.map Neg.neg Neg.neg) := by
      funext z
      simp [total,add_comm]
    rw [he,← Measure.map_map total_meas (component_symm.prod component_symm).measurable,
      (component_symm.prod component_symm).map_eq]
  exact h.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding

theorem component_pos {x : ℝ} (hx : x ∈ Ioo (-(1/4:ℝ)) (1/4))
    {U : Set ℝ} (ho : IsOpen U) (hu : x ∈ U) : 0 < component U := by
  rw [component,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ho.measurableSet]
  apply ENNReal.mul_pos (by norm_num)
  exact ((ho.inter isOpen_Ioo).measure_pos volume ⟨x,hu,hx⟩ |>.trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'

theorem quality_pos {x : ℝ} (hx : x ∈ Ioo (-(1/2:ℝ)) (1/2))
    {U : Set ℝ} (ho : IsOpen U) (hu : x ∈ U) : 0 < quality U := by
  have hx' : x/2 ∈ Ioo (-(1/4:ℝ)) (1/4) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hh : total ⁻¹' U ∈ 𝓝 (x/2,x/2) :=
    (ho.preimage (show Continuous total from continuous_fst.add continuous_snd)).mem_nhds
      (show x/2+x/2 ∈ U by rwa [add_halves])
  obtain ⟨A,B,hA,ha,hB,hb,h⟩ := mem_nhds_prod_iff'.mp hh
  rw [quality,Measure.map_apply total_meas ho.measurableSet]
  apply lt_of_lt_of_le _ (measure_mono h)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (component_pos hx' hA ha).ne' (component_pos hx' hB hb).ne'

theorem wedge {r s : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (hs : s ∈ Ico (0:ℝ) 1) (hrs : r < s) :
    0 < (quality.prod quality) {z : ℝ × ℝ | r*z.2 < z.1 ∧ z.1 < s*z.2} := by
  let U := {z : ℝ × ℝ | r*z.2 < z.1 ∧ z.1 < s*z.2}
  have ho : IsOpen U := (isOpen_lt (continuous_const.mul continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst (continuous_const.mul continuous_snd))
  have hx : ((r+s)/8,1/4) ∈ U := ⟨by linarith,by linarith⟩
  obtain ⟨A,B,hA,ha,hB,hb,h⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hx)
  apply lt_of_lt_of_le _ (measure_mono h)
  rw [Measure.prod_prod]
  apply ENNReal.mul_pos
  · exact (quality_pos ⟨by linarith [hr.1],by linarith [hs.2]⟩ hA ha).ne'
  exact (quality_pos ⟨by norm_num,by norm_num⟩ hB hb).ne'

end Market
end AHT.Applications.Design
