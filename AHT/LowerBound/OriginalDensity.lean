import AHT.LowerBound.ObservationDensity
import AHT.LowerBound.ThresholdLaw

/-! The original laws of the dense, boundary and threshold families
have bounded conditional densities in the event-based formulation. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

def OutcomePdf.toDensity {C : ℝ} (F : OutcomePdf d X C)
    {ρ : Measure (Model.Obs d X)} (ν : Measure (Point d)) (κ : Point d → Measure X)
    (hi : ∀ g : Model.Obs d X → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
      (∫ z, g z ∂ρ) = ∫ w, ∫ x, ∫ y, F.f (w,x,y) * g (w,x,y) ∂volume ∂κ w ∂ν) :
    ObservationDensity ρ C where
  toOutcomePdf := F
  disintegrate g hg hb := by
    rw [hi g hg hb,hi _ (meanY_meas F.measurable hg) (F.mean_bound hg hb)]
    apply integral_congr_ae
    filter_upwards with w
    apply integral_congr_ae
    filter_upwards with x
    change _ = ∫ y, F.f (w,x,y) * meanY F.f g (w,x,0)
    rw [integral_mul_const,F.mass,one_mul]
    rfl

variable [IsProbabilityMeasure μ]

namespace Model
variable (P : Model d J μ) (h : P.Functions)

def rearrange (z : Obs d X) : (Point d × X) × ℝ := ((z.1,z.2.1),z.2.2)

theorem rearrange_meas : Measurable (rearrange (X := X) (d := d)) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)

def originalPdf : OutcomePdf d X (max 1 (3*P.c/2)) where
  f := (fun z : (Point d × X) × ℝ => P.f h.val z.1.2 z.1.1 z.2) ∘ rearrange
  measurable := (P.f_measurable (h := h.val) h.property).comp rearrange_meas
  bounds z := P.response_bounds h.property z.2.1 z.1 z.2.2
  integrable x w := (P.response_probability h.val x w).1
  mass x w := (P.response_probability h.val x w).2

def originalDensity : ObservationDensity (P.obsLaw h) (max 1 (3*P.c/2)) :=
  (P.originalPdf h).toDensity P.G.law P.xLaw (by
    intro g hg hb
    haveI := P.conditional_markov h.property
    haveI := P.yKernel_markov h.property
    have hi : Integrable g (P.obsLaw h) := Integrable.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
    unfold obsLaw joint at hi ⊢
    have ha := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1
    rw [Measure.integral_compProd hi]
    apply integral_congr_ae
    filter_upwards [ha] with w hw
    unfold conditional at hw ⊢
    rw [ProbabilityTheory.integral_compProd hw, P.xKernel_apply]
    apply integral_congr_ae
    filter_upwards with x
    rw [P.yKernel_integral x w h.property]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _))

end Model

namespace Threshold.Setting
variable {P : Model d J μ} {L : ℕ} {Q : Pair L} {cD : ℝ} (F : Setting P Q cD)
    {θ : Fin J → ℝ} (hθ : Box θ)

def originalPdf (hθ : Box θ) : OutcomePdf d X (max 1 (3*P.c/2)) where
  f := F.pdf θ
  measurable := F.pdf_meas θ
  bounds z := F.f_bounds θ z.2.1 z.1 hθ z.2.2
  integrable := F.f_integrable θ
  mass := F.integral θ

def originalDensity (hθ : Box θ) : ObservationDensity (F.law θ) (max 1 (3*P.c/2)) :=
  (F.originalPdf hθ).toDensity P.G.law (fun _ => μ)
    (fun _ hg hb => F.integral_law θ hθ hg hb)

end Threshold.Setting
end AHT.LowerBound
