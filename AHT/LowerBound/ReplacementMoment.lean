import AHT.LowerBound.Replacement
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Conditional moments under independent outcome replacement. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.Replacement
open Bump

variable {B τ r : ℝ} (H : Replacement B τ r)
variable {d : ℕ} {X : Type*} [MeasurableSpace X]

def channel (H : Replacement B τ r) (d : ℕ) (X : Type*) [MeasurableSpace X] :
    Channel (Model.Obs d X) (Bool × ℝ) where
  noise := noise B τ r
  probability := H.noise_probability
  apply z := (z.1.1,z.1.2.1,if z.2.1 then z.1.2.2 else z.2.2)
  measurable := by
    apply Measurable.prodMk (measurable_fst.comp measurable_fst)
    apply Measurable.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))
    exact Measurable.ite ((measurableSet_singleton true).preimage
      (measurable_fst.comp measurable_snd)) (measurable_snd.comp
        (measurable_snd.comp measurable_fst)) (measurable_snd.comp measurable_snd)

abbrev model (H : Replacement B τ r) (d : ℕ) (X : Type*) [MeasurableSpace X] :=
  design d X B H.level

variable (ρ : Measure (Model.Obs d X)) [IsProbabilityMeasure ρ]
    (h : Candidates X B)

theorem average_score (z : Model.Obs d X) :
    ∫ u, (H.model d X).score h ((H.channel d X).apply (z,u)) ∂noise B τ r =
      r * (H.model d X).score h z := by
  haveI := H.draw_probability
  have he (y : ℝ) : (H.model d X).score h ((H.channel d X).apply (z,false,y)) =
      (Set.Iic (h.val z.2.1)).indicator (1:ℝ → ℝ) y - τ := by
    by_cases hy : y ≤ h.val z.2.1 <;> simp [AHT.Design.score,AHT.Design.below,model,design,channel,hy]
  have hz : (H.model d X).score h ((H.channel d X).apply (z,true,0)) =
      (H.model d X).score h z := by rfl
  have hm := ((H.model d X).score_meas h).comp
    ((H.channel d X).measurable.comp (measurable_prodMk_left (x := z)))
  have hi : Integrable ((Set.Iic (h.val z.2.1)).indicator (1:ℝ → ℝ)) (draw B τ r) :=
    (integrable_const (μ := draw B τ r) (1:ℝ)).indicator
    (measurableSet_Iic (a := h.val z.2.1))
  rw [H.noise_integral (f := fun u => (H.model d X).score h ((H.channel d X).apply (z,u)))
      hm (C := 1) (fun _ => (H.model d X).score_bound h _),hz]
  simp only [he]
  rw [integral_sub hi (integrable_const _),integral_indicator_one measurableSet_Iic,
    H.draw_mass measurableSet_Iic,H.fresh_cdf (h.property.2 _)]
  simp

omit [IsProbabilityMeasure ρ] in
theorem invariant {Y : Type*} [MeasurableSpace Y] {g : Model.Obs d X → Y}
    (hg : Measurable g) (he : ∀ z u, g ((H.channel d X).apply (z,u)) = g z) :
    ((H.channel d X).law ρ).map g = ρ.map g := by
  rw [Channel.law,Measure.map_map hg (H.channel d X).measurable,
    show g ∘ (H.channel d X).apply = g ∘ Prod.fst from funext (fun z => he z.1 z.2),
    ← Measure.map_map hg measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

omit [IsProbabilityMeasure ρ] in
theorem projection : MeasurePreserving Prod.fst ((H.channel d X).law ρ) (ρ.map Prod.fst) :=
  ⟨measurable_fst,H.invariant ρ measurable_fst (fun _ _ => rfl)⟩

theorem restricted_score (U : Set (Point d)) (hU : MeasurableSet U) :
    ∫ z in Prod.fst ⁻¹' U, (H.model d X).score h z ∂(H.channel d X).law ρ =
      r * ∫ z in Prod.fst ⁻¹' U, (H.model d X).score h z ∂ρ := by
  have hm : MeasurableSet ((Prod.fst : Model.Obs d X → Point d) ⁻¹' U) :=
    hU.preimage measurable_fst
  have hb (z : Model.Obs d X) : |(Prod.fst ⁻¹' U).indicator ((H.model d X).score h) z| ≤ 1 := by
    by_cases hz : z.1 ∈ U
    · rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' U from hz)]
      exact (H.model d X).score_bound h z
    simp [hz]
  rw [← integral_indicator hm, ← integral_indicator hm, (H.channel d X).integrate ρ
    (((H.model d X).score_meas h).indicator hm) hb, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.1 ∈ U
  · simpa [channel,hz] using H.average_score h z
  simp [channel,hz]

omit [IsProbabilityMeasure ρ] in
theorem factor :
    ∃ g : Point d → ℝ, Measurable g ∧
      ρ[(H.model d X).score h | (H.model d X).info] = g ∘ Prod.fst := by
  obtain ⟨g,hg,he⟩ := StronglyMeasurable.exists_eq_measurable_comp
    (f := (Prod.fst : Model.Obs d X → Point d))
    (stronglyMeasurable_condExp (μ := ρ) (f := (H.model d X).score h))
  exact ⟨g,hg.measurable,he⟩

theorem conditional :
    r • ρ[(H.model d X).score h | (H.model d X).info] =ᵐ[(H.channel d X).law ρ]
      ((H.channel d X).law ρ)[(H.model d X).score h | (H.model d X).info] := by
  let M := H.model d X
  obtain ⟨g,hg,he⟩ := H.factor ρ h
  have hi : Integrable (g ∘ Prod.fst) ρ := by rw [← he]; exact integrable_condExp
  have hj := (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mpr hi
  have hk := ((H.projection ρ).integrable_comp_of_integrable hj).const_mul r
  rw [he]
  apply ae_eq_condExp_of_forall_setIntegral_eq M.info_le
    ((M.score_mem _ h).integrable (by norm_num)) (fun _ _ _ => hk.integrableOn)
  · rintro _ ⟨U,hU,rfl⟩ _
    change (∫ z in Prod.fst ⁻¹' U, r * g z.1 ∂(H.channel d X).law ρ) =
        ∫ z in Prod.fst ⁻¹' U, M.score h z ∂(H.channel d X).law ρ
    rw [integral_const_mul, H.restricted_score ρ h U hU]
    have hu : MeasurableSet[M.info] (Prod.fst ⁻¹' U) := ⟨U,hU,rfl⟩
    have hscore := setIntegral_condExp M.info_le
      ((M.score_mem ρ h).integrable (by norm_num)) hu
    rw [← hscore,he]
    have hm : MeasurableSet ((Prod.fst : Model.Obs d X → Point d) ⁻¹' U) :=
      hU.preimage measurable_fst
    have hx : (Prod.fst ⁻¹' U).indicator (g ∘ Prod.fst) =
        (U.indicator g) ∘ (Prod.fst : Model.Obs d X → Point d) := by
      funext z
      by_cases hz : z.1 ∈ U <;> simp [hz]
    rw [← integral_indicator hm,← integral_indicator hm,hx]
    congr 1
    have hh (ν : Measure (Model.Obs d X)) :=
      integral_map (μ := ν) measurable_fst.aemeasurable
        (hg.indicator hU).aestronglyMeasurable
    exact (hh _).symm.trans (by rw [(H.projection ρ).map_eq]; exact hh ρ)
  have hm : Measurable[M.info] (Prod.fst : Model.Obs d X → Point d) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_const.mul (hg.comp hm)).aestronglyMeasurable

theorem norm :
    ‖(H.model d X).moment ((H.channel d X).law ρ) h‖ =
      r * ‖(H.model d X).moment ρ h‖ := by
  obtain ⟨g,hg,he⟩ := H.factor ρ h
  have hp : MeasurePreserving Prod.fst ρ (ρ.map Prod.fst) := ⟨measurable_fst,rfl⟩
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (((H.model d X).moment_ae _ h).trans
    (H.conditional ρ h).symm), eLpNorm_congr_ae ((H.model d X).moment_ae ρ h), he,
    eLpNorm_const_smul, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (H.projection ρ),
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hp,
    ENNReal.toReal_mul, toReal_enorm,Real.norm_eq_abs,abs_of_pos H.keep.1]

theorem zero_iff :
    (H.model d X).moment ((H.channel d X).law ρ) h = 0 ↔
      (H.model d X).moment ρ h = 0 := by
  rw [← norm_eq_zero,H.norm,mul_eq_zero,or_iff_right H.keep.1.ne',norm_eq_zero]

theorem separation (C : Classes (Candidates X B)) :
    C.separation ((H.model d X).moment ((H.channel d X).law ρ)) =
      r * C.separation ((H.model d X).moment ρ) := by
  have hr := H.keep.1
  apply le_antisymm
  · rw [← div_le_iff₀' hr,C.le_separation_iff]
    intro f hf
    rw [div_le_iff₀' hr, ← H.norm ρ f]
    exact C.separation_le _ hf
  apply (C.le_separation_iff _).mpr
  intro f hf
  rw [H.norm]
  exact mul_le_mul_of_nonneg_left (C.separation_le _ hf) hr.le

theorem identified (C : Classes (Candidates X B)) :
    C.identified ((H.model d X).moment ((H.channel d X).law ρ)) =
      C.identified ((H.model d X).moment ρ) := by
  ext φ
  simp only [Classes.identified,Set.mem_setOf_eq,H.zero_iff]

set_option maxHeartbeats 800000 in
def transfer (C : Classes (Candidates X B))
    (old new : ProbabilityMeasure (Model.Obs d X) → Prop)
    (closed : ∀ p : (H.model d X).admissible C old, new
      ⟨(H.channel d X).law (p.val : Measure _),inferInstance⟩) :
    Transfer (H.channel d X) ((H.model d X).problem C old) ((H.model d X).problem C new) r where
  map p := ⟨⟨(H.channel d X).law (p.val : Measure _),inferInstance⟩,closed p,by
    change (C.identified ((H.model d X).moment ((H.channel d X).law (p.val : Measure _)))).Nonempty
    rw [H.identified]
    exact p.property.2⟩
  pos := H.keep.1
  law _ := rfl
  null p hp := by
    change C.isNull ((H.model d X).moment ((H.channel d X).law (p.val : Measure _)))
    rw [Classes.isNull,H.identified]
    exact hp
  distance p := by
    change r * C.separation ((H.model d X).moment (p.val : Measure _)) ≤
      C.separation ((H.model d X).moment ((H.channel d X).law (p.val : Measure _)))
    rw [H.separation]

end AHT.LowerBound.Replacement
