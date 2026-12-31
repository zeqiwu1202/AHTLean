import AHT.Core.Quantile
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Conditional density in Assumption 3.1 and the strip probability used
in Lemmas B.6 and B.7. All events keep the strict left endpoint. -/
open MeasureTheory Filter Set
noncomputable section
namespace AHT.Design
variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] (D : Design H X W Z)

abbrev xwInfo := MeasurableSpace.comap D.x ‹MeasurableSpace X› ⊔ D.info

theorem xwInfo_le : D.xwInfo ≤ ‹MeasurableSpace Z› := sup_le D.x_meas.comap_le D.info_le

def strip (l u : X → ℝ) : Set Z := {z | l (D.x z) < D.Y z ∧ D.Y z ≤ u (D.x z)}

theorem strip_meas {l u : X → ℝ} (hl : Measurable l) (hu : Measurable u) :
    MeasurableSet (D.strip l u) :=
  (measurableSet_lt (hl.comp D.x_meas) D.Y_meas).inter
    (measurableSet_le D.Y_meas (hu.comp D.x_meas))

variable (μ : Measure Z)

/-- A bounded version of the conditional density. Its disintegration
identity is stated for all measurable joint events, including those with
thresholds depending on X and W. -/
structure ConditionalDensity (B : ℝ) where
  f : X × W × ℝ → ℝ
  measurable : Measurable f
  bounds : ∀ x w t, f (x,w,t) ∈ Icc 0 B
  integrable : ∀ x w, Integrable (fun t => f (x,w,t)) volume
  mass : ∀ x w, ∫ t, f (x,w,t) = 1
  conditional : ∀ s : Set (X × W × ℝ), MeasurableSet s →
    μ[({z | (D.x z, D.w z, D.Y z) ∈ s}.indicator (fun _ => (1 : ℝ))) | D.xwInfo] =ᵐ[μ]
      fun z => ∫ t in {y | (D.x z, D.w z, y) ∈ s}, f (D.x z, D.w z, t)

variable {D μ} {B : ℝ} (F : D.ConditionalDensity μ B)

namespace ConditionalDensity
include F

theorem strip_prob {l u : X → ℝ} (hl : Measurable l) (hu : Measurable u) :
    ∀ᵐ z ∂μ, μ[(D.strip l u).indicator (fun _ => (1 : ℝ)) | D.xwInfo] z ∈
      Icc 0 (B * max (u (D.x z) - l (D.x z)) 0) := by
  let s : Set (X × W × ℝ) := {p | l p.1 < p.2.2 ∧ p.2.2 ≤ u p.1}
  have hs : MeasurableSet s :=
    (measurableSet_lt (hl.comp measurable_fst) measurable_snd.snd).inter
      (measurableSet_le measurable_snd.snd (hu.comp measurable_fst))
  filter_upwards [F.conditional s hs] with z hz
  change μ[(D.strip l u).indicator (fun _ => (1 : ℝ)) | D.xwInfo] z =
    ∫ t in Ioc (l (D.x z)) (u (D.x z)), F.f (D.x z, D.w z, t) at hz
  rw [hz]
  refine ⟨integral_nonneg fun t => (F.bounds _ _ t).1, ?_⟩
  calc
    _ ≤ ∫ _ in Ioc (l (D.x z)) (u (D.x z)), B :=
      integral_mono (F.integrable _ _).integrableOn (integrable_const _) fun t => (F.bounds _ _ t).2
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_comm]

end ConditionalDensity
end AHT.Design
