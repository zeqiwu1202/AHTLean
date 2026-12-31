import AHT.Core.Density
import AHT.LowerBound.BoundaryLimit

/-! Densities with an integral formula against bounded measurable functions.
This implies the event-based core conditional density requirement. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

def outcome (z : Model.Obs d X) (y : ℝ) : Model.Obs d X := (z.1,z.2.1,y)

theorem outcome_measurable : Measurable (Function.uncurry (outcome (d := d) (X := X))) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

def meanY (f g : Model.Obs d X → ℝ) (z : Model.Obs d X) :=
  ∫ y, f (outcome z y) * g (outcome z y)

theorem meanY_meas {f g : Model.Obs d X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (meanY f g) :=
  ((hf.comp outcome_measurable).mul
    (hg.comp outcome_measurable)).stronglyMeasurable.integral_prod_right'.measurable

structure OutcomePdf (d : ℕ) (X : Type*) [MeasurableSpace X] (C : ℝ) where
  f : Model.Obs d X → ℝ
  measurable : Measurable f
  bounds : ∀ z, f z ∈ Set.Icc 0 C
  integrable : ∀ x w, Integrable (fun y => f (w,x,y)) volume
  mass : ∀ x w, ∫ y, f (w,x,y) = 1

namespace OutcomePdf
variable {C : ℝ} (F : OutcomePdf d X C)

theorem mul_integrable {g : Model.Obs d X → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (z : Model.Obs d X) :
    Integrable (fun y => F.f (outcome z y) * g (outcome z y)) volume :=
  (F.integrable z.2.1 z.1).mul_bdd
    ((hg.comp outcome_measurable).comp (measurable_prodMk_left (x := z))).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hb (outcome z y))

theorem mean_bound {g : Model.Obs d X → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (z : Model.Obs d X) : |meanY F.f g z| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ((integral_mono (F.mul_integrable hg hb z).abs
    (F.integrable z.2.1 z.1) ?_).trans_eq (F.mass _ _))
  intro y
  change |F.f (outcome z y) * g (outcome z y)| ≤ F.f (outcome z y)
  rw [abs_mul,abs_of_nonneg (F.bounds _).1]
  exact mul_le_of_le_one_right (F.bounds _).1 (hb _)

end OutcomePdf

structure ObservationDensity (ρ : Measure (Model.Obs d X)) (C : ℝ) extends OutcomePdf d X C where
  disintegrate : ∀ g : Model.Obs d X → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
    (∫ z, g z ∂ρ) = ∫ z, meanY f g z ∂ρ

namespace ObservationDensity
variable {ρ : Measure (Model.Obs d X)} {C : ℝ} (F : ObservationDensity ρ C)

variable [IsProbabilityMeasure ρ] {B τ : ℝ} (ht : τ ∈ Set.Ioo (0:ℝ) 1)

theorem conditional {g : Model.Obs d X → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) :
    (meanY F.f g) =ᵐ[ρ] ρ[g | (design d X B ht).xwInfo] := by
  let D := design d X B ht
  have hi : Integrable g ρ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hj : Integrable (meanY F.f g) ρ :=
    Integrable.of_bound (meanY_meas F.measurable hg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact F.mean_bound hg hb z)
  apply ae_eq_condExp_of_forall_setIntegral_eq D.xwInfo_le hi
    (fun _ _ _ => hj.integrableOn)
  · have he : D.xwInfo = MeasurableSpace.comap (fun z => (D.x z,D.w z)) inferInstance :=
      (MeasurableSpace.comap_prodMk D.x D.w).symm
    intro S hS _
    have hm := D.xwInfo_le _ hS
    rw [he] at hS
    obtain ⟨U,hU,rfl⟩ := hS
    have hu (z : Model.Obs d X) : |((fun z => (D.x z,D.w z)) ⁻¹' U).indicator g z| ≤ 1 := by
      by_cases hz : (D.x z,D.w z) ∈ U <;> simp [hz,hb]
    rw [← integral_indicator hm,← integral_indicator hm,F.disintegrate _ (hg.indicator hm) hu]
    apply integral_congr_ae
    filter_upwards with z
    have hi' (y : ℝ) : (D.x (outcome z y),D.w (outcome z y)) = (D.x z,D.w z) := rfl
    by_cases hz : (D.x z,D.w z) ∈ U <;> simp [meanY,hi',hz]
  have ho : Measurable[D.xwInfo.prod (inferInstance : MeasurableSpace ℝ)]
      (Function.uncurry (outcome (d := d) (X := X))) := by
    have hx : Measurable[D.xwInfo] D.x := Measurable.of_comap_le le_sup_left
    have hw : Measurable[D.xwInfo] D.w := Measurable.of_comap_le le_sup_right
    exact (hw.comp measurable_fst).prodMk ((hx.comp measurable_fst).prodMk measurable_snd)
  have hm : StronglyMeasurable[D.xwInfo] (meanY F.f g) := by
    letI : MeasurableSpace (Model.Obs d X) := D.xwInfo
    exact ((F.measurable.comp ho).mul (hg.comp ho)).stronglyMeasurable.integral_prod_right'
  exact hm.aestronglyMeasurable

def coreDensity (B : ℝ) : (design d X B ht).ConditionalDensity ρ C where
  f p := F.f (p.2.1,p.1,p.2.2)
  measurable := F.measurable.comp
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  bounds _ _ _ := F.bounds _
  integrable := F.integrable
  mass := F.mass
  conditional s hs := by
    let D := design d X B ht
    let S := {z | (D.x z,D.w z,D.Y z) ∈ s}
    have hS : MeasurableSet S :=
      hs.preimage (D.x_meas.prodMk (D.w_meas.prodMk D.Y_meas))
    have hb (z : Model.Obs d X) : |S.indicator (fun _ => (1:ℝ)) z| ≤ 1 := by
      by_cases hz : z ∈ S <;> simp [hz]
    refine (F.conditional (B := B) ht (measurable_const.indicator hS) hb).symm.trans
      (Filter.Eventually.of_forall ?_)
    intro z
    have hu : MeasurableSet {y | (D.x z,D.w z,y) ∈ s} :=
      hs.preimage (measurable_prodMk_left.comp measurable_prodMk_left)
    change meanY F.f _ z = ∫ y in {y | (D.x z,D.w z,y) ∈ s}, F.f (outcome z y)
    rw [meanY,← integral_indicator hu]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : (D.x z,D.w z,y) ∈ s
    · change F.f (outcome z y) * S.indicator (fun _ => (1:ℝ)) (outcome z y) = _
      rw [Set.indicator_of_mem (show outcome z y ∈ S from hy),
        Set.indicator_of_mem (show y ∈ {y | (D.x z,D.w z,y) ∈ s} from hy), mul_one]
    rw [Set.indicator_of_notMem (show outcome z y ∉ S from hy),
      Set.indicator_of_notMem (show y ∉ {y | (D.x z,D.w z,y) ∈ s} from hy), mul_zero]

end ObservationDensity
end AHT.LowerBound
