import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Doubly stochastic densities over two given probability measures. -/
noncomputable section
open MeasureTheory Filter Set
namespace AHT.Common.Kernel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

structure Balanced (μ : Measure X) (ν : Measure Y) (r : X × Y → ℝ) : Prop where
  meas : Measurable r
  pos : ∀ᵐ z ∂μ.prod ν, 0 ≤ r z
  row : ∀ᵐ x ∂μ, ∫ y, r (x,y) ∂ν = 1
  col : ∀ᵐ y ∂ν, ∫ x, r (x,y) ∂μ = 1

def tilt (μ : Measure X) (ν : Measure Y) (r : X × Y → ℝ) :=
  (μ.prod ν).withDensity (fun z => ENNReal.ofReal (r z))

namespace Balanced
variable {r : X × Y → ℝ} (h : Balanced μ ν r)
include h

omit [SFinite μ] [SFinite ν] in
theorem integral (f : X × Y → ℝ) :
    ∫ z, f z ∂tilt μ ν r = ∫ z, r z * f z ∂μ.prod ν := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul₀ h.meas.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.pos] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

theorem flip : Balanced ν μ (r ∘ Prod.swap) := by
  refine ⟨h.meas.comp measurable_swap,?_,h.col,h.row⟩
  exact (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h.pos

omit [SFinite μ] in
theorem row_sum : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (r (x,y)) ∂ν = 1 := by
  filter_upwards [h.row,Measure.ae_ae_of_ae_prod h.pos] with x hx hp
  have hi : Integrable (fun y => r (x,y)) ν := by
    by_contra hn
    rw [integral_undef hn] at hx
    exact zero_ne_one hx
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,hx,ENNReal.ofReal_one]

theorem first : (tilt μ ν r).map Prod.fst = μ := by
  ext s hs
  have he : Prod.fst ⁻¹' s = s ×ˢ (univ : Set Y) := by ext; simp
  rw [Measure.map_apply measurable_fst hs,tilt,withDensity_apply _ (measurable_fst hs),he,
    setLIntegral_prod _ h.meas.ennreal_ofReal.aemeasurable,Measure.restrict_univ]
  apply Eq.trans (lintegral_congr_ae (ae_restrict_of_ae (s := s) h.row_sum))
  simp

theorem second : (tilt μ ν r).map Prod.snd = ν := by
  ext s hs
  have he : Prod.snd ⁻¹' s = (univ : Set X) ×ˢ s := by ext; simp
  rw [Measure.map_apply measurable_snd hs,tilt,withDensity_apply _ (measurable_snd hs),he,
    setLIntegral_prod_symm _ h.meas.ennreal_ofReal.aemeasurable,Measure.restrict_univ]
  apply Eq.trans (lintegral_congr_ae (ae_restrict_of_ae (s := s) h.flip.row_sum))
  simp

theorem probability [IsProbabilityMeasure μ] : IsProbabilityMeasure (tilt μ ν r) := by
  constructor
  have he := congrArg (fun ρ : Measure X => ρ univ) h.first
  simpa [Measure.map_apply measurable_fst] using he

end Balanced
end AHT.Common.Kernel
