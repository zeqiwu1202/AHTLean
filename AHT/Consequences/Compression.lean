import AHT.Consequences.Sieve
import AHT.Covariance.Population
import AHT.Core.Quantile

/-! # The cross moment is the finite compression of conditional expectation -/

namespace AHT.Consequences
noncomputable section

open MeasureTheory Filter ContinuousLinearMap Spectral Covariance
open scoped RealInnerProductSpace

theorem projected_unit_iff {E F R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [CompleteSpace F] [FiniteDimensional ℝ R] [Nontrivial R]
    (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (c : ℝ) :
    c ≤ minStretch ((analysisMap V).comp (synth B)) ↔
      ∀ z ∈ Set.range B, ‖z‖ = 1 → c ≤ ‖projector V z‖ := by
  rw [← guided_min]
  constructor
  · rintro h _ ⟨z,rfl⟩ hz
    rw [B.norm_map] at hz
    have h' := minStretch_le (guided V B) z
    rw [hz,mul_one] at h'
    exact h.trans h'
  · intro h
    obtain ⟨z,hz,he⟩ := minStretch_attained (guided V B)
    rw [he]
    exact h _ (Set.mem_range_self z) ((B.norm_map z).trans hz)

variable {X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {μ : Measure Z} {ρ : Measure X} {ξ : Measure W} {x : Z → X} {w : Z → W}
    (hx : MeasurePreserving x μ ρ) (hw : MeasurePreserving w μ ξ)

def conditional : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ξ :=
  (adjoint (Lp.compMeasurePreservingₗᵢ ℝ w hw).toContinuousLinearMap).comp
    (Lp.compMeasurePreservingₗᵢ ℝ x hx).toContinuousLinearMap

theorem joint (f : Lp ℝ 2 ρ) (g : Lp ℝ 2 ξ) :
    ⟪conditional hx hw f,g⟫ = ∫ z, f (x z) * g (w z) ∂μ := by
  rw [conditional,comp_apply,adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f hx,Lp.coeFn_compMeasurePreserving g hw]
    with z hz hy
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) hz hy

variable [IsProbabilityMeasure μ]

theorem conditional_ae (f : Lp ℝ 2 ρ) :
    (conditional hx hw f) ∘ w =ᵐ[μ] μ[f ∘ x | MeasurableSpace.comap w ‹MeasurableSpace W›] := by
  haveI : IsProbabilityMeasure ξ := by rw [← hw.map_eq]; exact Measure.isProbabilityMeasure_map hw.measurable.aemeasurable
  have hf := ((Lp.memLp f).comp_measurePreserving hx).integrable (by norm_num)
  have hg := ((Lp.memLp (conditional hx hw f)).comp_measurePreserving hw).integrable (by norm_num)
  apply ae_eq_condExp_of_forall_setIntegral_eq hw.measurable.comap_le hf
    (fun _ _ _ => hg.integrableOn)
  · rintro _ ⟨s,hs,rfl⟩ _
    let i := s.indicator (fun _ => (1:ℝ))
    have hi : MemLp i 2 ξ := (memLp_const _).indicator hs
    have he := joint hx hw f (hi.toLp _)
    rw [← (Lp.compMeasurePreservingₗᵢ ℝ w hw).inner_map_map, L2.inner_def] at he
    rw [← integral_indicator (hs.preimage hw.measurable),← integral_indicator (hs.preimage hw.measurable)]
    refine Eq.trans ?_ (he.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hw.quasiMeasurePreserving.ae hi.coeFn_toLp,
        Lp.coeFn_compMeasurePreserving (conditional hx hw f) hw,
        Lp.coeFn_compMeasurePreserving (hi.toLp _) hw] with z hz hy hu
      change ((w ⁻¹' s).indicator ((conditional hx hw f) ∘ w)) z =
        ⟪Lp.compMeasurePreserving w hw (conditional hx hw f) z,
          Lp.compMeasurePreserving w hw (hi.toLp _) z⟫
      rw [Real.inner_apply,hy,hu,Function.comp_apply,Function.comp_apply,hz]
      by_cases h : w z ∈ s <;> simp [i,h]
    · apply integral_congr_ae
      filter_upwards [hw.quasiMeasurePreserving.ae hi.coeFn_toLp] with z hz
      rw [hz]
      by_cases h : w z ∈ s <;> simp [i,h]
  exact ((Lp.stronglyMeasurable (conditional hx hw f)).comp_measurable
    (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem cross_compression {ψ : X → E} {b : W → F} {v : ℝ}
    (hψ : White μ (ψ ∘ x) v) (hb : White μ (b ∘ w) v)
    (U : E →ₗᵢ[ℝ] Lp ℝ 2 ρ) (B : F →ₗᵢ[ℝ] Lp ℝ 2 ξ)
    (hU : ∀ a, ⇑(U a) =ᵐ[ρ] fun t => ⟪ψ t,a⟫)
    (hB : ∀ a, ⇑(B a) =ᵐ[ξ] fun t => ⟪b t,a⟫) :
    cross μ (ψ ∘ x) (b ∘ w) = compression U B (conditional hx hw) := by
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro d
  rw [real_inner_comm d,hψ.bilinear hb,compression,comp_apply,
    comp_apply,analysisMap,adjoint_inner_left]
  change _ = ⟪conditional hx hw (U a),B d⟫
  rw [joint]
  apply integral_congr_ae
  filter_upwards [hx.quasiMeasurePreserving.ae (hU a),
    hw.quasiMeasurePreserving.ae (hB d)] with z hz hy
  exact congrArg₂ (· * ·) hz.symm hy.symm

end
end AHT.Consequences
