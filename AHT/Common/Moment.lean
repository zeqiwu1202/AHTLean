import AHT.Common.Channel

/-! Conditional moments after whole-observation replacement. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound
namespace AHT.Common
variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {ω : ℝ} {K : Replacement Z ω} {D : Design I X W Z} {μ : Measure Z}
  [IsProbabilityMeasure μ]

structure Compatible (D : Design I X W Z) (K : Replacement Z ω) (μ : Measure Z) : Prop where
  same : K.tail.map D.w = μ.map D.w
  fresh : ∀ f, ∀ s : Set W, MeasurableSet s → ∫ z in D.w ⁻¹' s, D.score f z ∂K.tail = 0

namespace Compatible
variable (h : Compatible D K μ) (f : I)

theorem factor (D : Design I X W Z) (μ : Measure Z) (f : I) :
    ∃ g : W → ℝ, Measurable g ∧ μ[D.score f | D.info] = g ∘ D.w := by
  obtain ⟨g,hg,he⟩ := StronglyMeasurable.exists_eq_measurable_comp (f := D.w)
    (stronglyMeasurable_condExp (μ := μ) (f := D.score f))
  exact ⟨g,hg.measurable,he⟩

include h
theorem preserve : MeasurePreserving D.w (K.law μ) (μ.map D.w) :=
  ⟨D.w_meas,K.marginal μ D.w_meas h.same⟩

theorem score (s : Set W) (hs : MeasurableSet s) :
    ∫ z in D.w ⁻¹' s, D.score f z ∂K.law μ = ω * ∫ z in D.w ⁻¹' s, D.score f z ∂μ := by
  have hm := hs.preimage D.w_meas
  rw [← integral_indicator hm,K.integral μ ((D.score_meas f).indicator hm) (C := 1) ?_,
    integral_indicator hm,integral_indicator hm,h.fresh f s hs,mul_zero,add_zero]
  intro z
  by_cases hz : z ∈ D.w ⁻¹' s
  · rw [Set.indicator_of_mem hz]
    exact D.score_bound f z
  · simp [hz]

theorem conditional :
    ω • μ[D.score f | D.info] =ᵐ[K.law μ] (K.law μ)[D.score f | D.info] := by
  obtain ⟨g,hg,he⟩ := factor D μ f
  have hi : Integrable (g ∘ D.w) μ := by rw [← he]; exact integrable_condExp
  have hj := (integrable_map_measure hg.aestronglyMeasurable D.w_meas.aemeasurable).mpr hi
  have hk := (h.preserve.integrable_comp_of_integrable hj).const_mul ω
  rw [he]
  apply ae_eq_condExp_of_forall_setIntegral_eq D.info_le
    ((D.score_mem _ f).integrable (by norm_num)) (fun _ _ _ => hk.integrableOn)
  · rintro _ ⟨s,hs,rfl⟩ _
    change (∫ z in D.w ⁻¹' s, ω * g (D.w z) ∂K.law μ) = _
    rw [integral_const_mul, h.score f s hs]
    have hu : MeasurableSet[D.info] (D.w ⁻¹' s) := ⟨s,hs,rfl⟩
    have hz := setIntegral_condExp D.info_le ((D.score_mem μ f).integrable (by norm_num)) hu
    rw [← hz,he]
    have hm := hs.preimage D.w_meas
    have hx : (D.w ⁻¹' s).indicator (g ∘ D.w) = (s.indicator g) ∘ D.w := by
      funext z
      by_cases hz : D.w z ∈ s <;> simp [hz]
    rw [← integral_indicator hm,← integral_indicator hm]
    change ω * (∫ z, (D.w ⁻¹' s).indicator (g ∘ D.w) z ∂K.law μ) = _
    rw [hx]
    congr 1
    have hh (ν : Measure Z) :=
      integral_map (μ := ν) D.w_meas.aemeasurable (hg.indicator hs).aestronglyMeasurable
    exact (hh _).symm.trans (by rw [h.preserve.map_eq]; exact hh μ)
  have hm : Measurable[D.info] D.w := Measurable.of_comap_le le_rfl
  exact (measurable_const.mul (hg.comp hm)).aestronglyMeasurable

theorem norm :
    ‖D.moment (K.law μ) f‖ = ω * ‖D.moment μ f‖ := by
  obtain ⟨g,hg,he⟩ := factor D μ f
  have hp : MeasurePreserving D.w μ (μ.map D.w) := ⟨D.w_meas,rfl⟩
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae ((D.moment_ae _ f).trans (h.conditional f).symm),
    eLpNorm_congr_ae (D.moment_ae μ f), he,eLpNorm_const_smul,
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable h.preserve,
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hp,ENNReal.toReal_mul,
    toReal_enorm,Real.norm_eq_abs,abs_of_pos K.weight.1]

theorem zero_iff : D.moment (K.law μ) f = 0 ↔ D.moment μ f = 0 := by
  rw [← norm_eq_zero,h.norm,mul_eq_zero,or_iff_right K.weight.1.ne',norm_eq_zero]

theorem identified (C : Classes I) :
    C.identified (D.moment (K.law μ)) = C.identified (D.moment μ) := by
  ext φ
  simp only [Classes.identified,Set.mem_setOf_eq,h.zero_iff]

theorem separation (C : Classes I) :
    C.separation (D.moment (K.law μ)) = ω * C.separation (D.moment μ) := by
  have hr := K.weight.1
  apply le_antisymm
  · rw [← div_le_iff₀' hr,C.le_separation_iff]
    intro g hg
    rw [div_le_iff₀' hr, ← h.norm g]
    exact C.separation_le _ hg
  apply (C.le_separation_iff _).mpr
  intro g hg
  rw [h.norm]
  exact mul_le_mul_of_nonneg_left (C.separation_le _ hg) hr.le

end Compatible
end AHT.Common
