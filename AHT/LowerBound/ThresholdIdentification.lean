import AHT.LowerBound.ThresholdMoment

/-! The conditional expectation under the product-reference construction
is the two-term moment computed by integration. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Threshold.Setting
open Bump Design

variable {d J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {P : Model d J μ} {Q : Pair L} {cD : ℝ} (F : Setting P Q cD) {θ : Fin J → ℝ}
    (hθ : Box θ) (φ : P.Functions)

include hθ in
theorem product_design : MeasurePreserving (fun z : Model.Obs d X => (z.1,z.2.1))
    (F.law θ) (P.G.law.prod μ) := by
  let π := fun z : Model.Obs d X => (z.1,z.2.1)
  have hm : Measurable π := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨hm, ?_⟩
  ext U hU
  rw [Measure.map_apply hm hU]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (F.law θ).real (π ⁻¹' U) = (P.G.law.prod μ).real U
  have hi (z : Model.Obs d X) : |(π ⁻¹' U).indicator (1 : Model.Obs d X → ℝ) z| ≤ 1 := by
    by_cases hz : π z ∈ U <;> simp [hz]
  have hu : Integrable (U.indicator (1 : Point d × X → ℝ)) (P.G.law.prod μ) :=
    (integrable_const _).indicator hU
  rw [← integral_indicator_one (hU.preimage hm),← integral_indicator_one hU,
    F.integral_law _ hθ (g := (π ⁻¹' U).indicator 1) (measurable_const.indicator (hU.preimage hm)) hi,integral_prod _ hu]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => integral_congr_ae ?_
  filter_upwards with x
  by_cases hx : (w,x) ∈ U <;> simp [π,hx,F.integral]

include hθ in
theorem projection : MeasurePreserving Prod.fst (F.law θ) P.G.law :=
  by
    have h := measurePreserving_fst.comp (F.product_design hθ)
    exact h

include hθ in
theorem conditional_expectation :
    (F.moment θ φ ∘ Prod.fst) =ᵐ[F.law θ]
      (F.law θ)[P.core.score φ | P.core.info] := by
  have hi := (P.core.score_mem (F.law θ) φ).integrable (by norm_num)
  have hm := (F.projection hθ).integrable_comp_of_integrable
    ((F.moment_mem θ φ).integrable (by norm_num))
  apply ae_eq_condExp_of_forall_setIntegral_eq P.core.info_le hi
    (fun _ _ _ => hm.integrableOn)
  · rintro _ ⟨U,hU,rfl⟩ _
    change (∫ z in Prod.fst ⁻¹' U, (F.moment θ φ ∘ Prod.fst) z ∂F.law θ) =
      ∫ z in Prod.fst ⁻¹' U, P.core.score φ z ∂F.law θ
    have hU' : MeasurableSet ((Prod.fst : Model.Obs d X → Point d) ⁻¹' U) :=
      hU.preimage measurable_fst
    have he : (Prod.fst ⁻¹' U).indicator (F.moment θ φ ∘ Prod.fst) =
        (U.indicator (F.moment θ φ)) ∘ (Prod.fst : Model.Obs d X → Point d) := by
      funext z
      by_cases hz : z.1 ∈ U <;> simp [hz]
    have hb (z : Model.Obs d X) :
        |(Prod.fst ⁻¹' U).indicator (P.core.score φ) z| ≤ 1 := by
      by_cases hz : z.1 ∈ U
      · rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' U from hz)]
        exact P.core.score_bound φ z
      simp [hz]
    rw [← integral_indicator hU',← integral_indicator hU',he,
      F.integral_law _ hθ ((P.core.score_meas φ).indicator hU') hb]
    have hmap := integral_map (μ := F.law θ) measurable_fst.aemeasurable
      ((F.moment_meas θ φ).indicator hU).aestronglyMeasurable
    rw [(F.projection hθ).map_eq] at hmap
    refine hmap.symm.trans (integral_congr_ae ?_)
    filter_upwards with w
    by_cases hw : w ∈ U
    · simpa [hw] using (F.conditional θ φ w).symm
    simp [hw]
  · have hw : Measurable[P.core.info] (Prod.fst : Model.Obs d X → Point d) :=
      Measurable.of_comap_le le_rfl
    exact ((F.moment_meas θ φ).comp hw).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem slope_integral (θ : Fin J → ℝ) :
    inner ℝ ((F.moment_mem θ φ).toLp (F.moment θ φ)) (P.G.profiles.u none) =
      F.slope θ φ := by
  have hv : ∫ w, P.G.u none w * P.G.u none w ∂P.G.law = 1 := by
    rw [← P.G.inner_eq (P.G.u_mem none) (P.G.u_mem none)]
    simpa using (orthonormal_iff_ite.mp P.G.u_orthonormal none none)
  have hi := (P.G.u_mem none).integrable (by norm_num)
  have hj : Integrable (fun w => P.G.u none w * P.G.u none w) P.G.law :=
    (P.G.u_mem none).integrable_mul (P.G.u_mem none)
  change inner ℝ _ ((P.G.u_mem none).toLp _) = _
  rw [P.G.inner_eq]
  simp only [moment,add_mul,mul_assoc]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,hv,P.G.u_mean, mul_zero,zero_add,mul_one]

include hθ in
theorem slope_bound_norm :
    F.slope θ φ ≤ ‖P.core.moment (F.law θ) φ‖ := by
  have h := real_inner_le_norm ((F.moment_mem θ φ).toLp _) (P.G.profiles.u none)
  rw [F.slope_integral φ θ, P.G.profiles.orthonormal.norm_eq_one, mul_one] at h
  rw [Lp.norm_def,eLpNorm_congr_ae ((P.core.moment_ae (F.law θ) φ).trans
    (F.conditional_expectation hθ φ).symm),eLpNorm_comp_measurePreserving
      (F.moment_meas θ φ).aestronglyMeasurable (F.projection hθ)]
  simpa only [Lp.norm_def,eLpNorm_congr_ae (F.moment_mem θ φ).coeFn_toLp] using h

end AHT.LowerBound.Threshold.Setting
