import AHT.LowerBound.ObservationDensity
import AHT.LowerBound.ReplacementMoment

/-! Actual density after the independent outcome replacement, including
the disintegration formula under the changed law. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.Replacement

variable {d : ℕ} {X : Type*} [MeasurableSpace X]
    {B τ r C D : ℝ} (H : Replacement B τ r)
    {ρ : Measure (Model.Obs d X)} (F : ObservationDensity ρ C)

def freshPdf (H : Replacement B τ r) (d : ℕ) (X : Type*) [MeasurableSpace X] :
    OutcomePdf d X r where
  f z := fresh B τ r z.2.2
  measurable := (fresh_meas B τ r).comp (measurable_snd.comp measurable_snd)
  bounds z := H.fresh_bounds z.2.2
  integrable _ _ := fresh_integrable B τ r
  mass _ _ := H.fresh_total

def mixturePdf (hD : r * (C+1) ≤ D) : OutcomePdf d X D where
  f z := r * F.f z + (1-r) * fresh B τ r z.2.2
  measurable := (measurable_const.mul F.measurable).add
    (measurable_const.mul (H.freshPdf d X).measurable)
  bounds z := by
    have hr := H.keep.1.le
    have hs := sub_nonneg.mpr H.keep.2.le
    obtain ⟨h₀,h₁⟩ := F.bounds z
    obtain ⟨h₂,h₃⟩ := H.fresh_bounds z.2.2
    refine ⟨by positivity, (add_le_add (mul_le_mul_of_nonneg_left h₁ hr)
      (mul_le_mul_of_nonneg_left h₃ hs)).trans (le_trans ?_ hD)⟩
    nlinarith [sq_nonneg r]
  integrable x w := ((F.integrable x w).const_mul _).add ((fresh_integrable B τ r).const_mul _)
  mass x w := by
    rw [integral_add ((F.integrable x w).const_mul _) ((fresh_integrable B τ r).const_mul _),
      integral_const_mul, integral_const_mul,F.mass,H.fresh_total]
    ring

theorem mixture_mean (hD : r * (C+1) ≤ D) {g : Model.Obs d X → ℝ}
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) (z : Model.Obs d X) :
    meanY (H.mixturePdf F hD).f g z =
      r * meanY F.f g z + (1-r) * meanY (H.freshPdf d X).f g z := by
  unfold meanY
  change (∫ y, (r * F.f (outcome z y) + (1-r) * (H.freshPdf d X).f (outcome z y)) *
    g (outcome z y)) = _
  simp only [add_mul,mul_assoc]
  rw [integral_add ((F.mul_integrable hg hb z).const_mul _)
    (((H.freshPdf d X).mul_integrable hg hb z).const_mul _),
    integral_const_mul,integral_const_mul]

theorem average_g {g : Model.Obs d X → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (z : Model.Obs d X) :
    ∫ u, g ((H.channel d X).apply (z,u)) ∂(H.channel d X).noise =
      r * g z + (1-r) * meanY (H.freshPdf d X).f g z := by
  have hm := hg.comp ((H.channel d X).measurable.comp (measurable_prodMk_left (x := z)))
  have hn := H.noise_integral (f := fun u => g ((H.channel d X).apply (z,u)))
    hm (C := 1) (fun _ => hb _)
  refine hn.trans ?_
  change r * g z + (1-r) * (∫ y, g (outcome z y) ∂draw B τ r) =
    r * g z + (1-r) * (∫ y, fresh B τ r y * g (outcome z y))
  rw [draw,integral_withDensity_eq_integral_toReal_smul₀
    (fresh_meas B τ r).ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (H.fresh_bounds _).1,smul_eq_mul]

variable [IsProbabilityMeasure ρ]

def density (hD : r * (C+1) ≤ D) : ObservationDensity ((H.channel d X).law ρ) D where
  toOutcomePdf := H.mixturePdf F hD
  disintegrate g hg hb := by
    let L := H.mixturePdf F hD
    have hM := meanY_meas L.measurable hg
    have hm := L.mean_bound hg hb
    have hi {f : Model.Obs d X → ℝ} (hf : Measurable f) (hu : ∀ z, |f z| ≤ 1) :
        Integrable f ρ := Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hu z)
    have hj := hi (meanY_meas (H.freshPdf d X).measurable hg)
      ((H.freshPdf d X).mean_bound hg hb)
    have hk := hi (meanY_meas F.measurable hg) (F.mean_bound hg hb)
    rw [(H.channel d X).integrate ρ hg hb,(H.channel d X).integrate ρ hM hm]
    have he (z : Model.Obs d X) :
        (∫ u, meanY L.f g ((H.channel d X).apply (z,u)) ∂(H.channel d X).noise) =
          meanY L.f g z := by
      change (∫ _ : Bool × ℝ, meanY L.f g z ∂(H.channel d X).noise) = _
      simp
    simp only [H.average_g hg hb, he]
    simp only [L,H.mixture_mean F hD hg hb]
    rw [integral_add ((hi hg hb).const_mul _) (hj.const_mul _),
      integral_add (hk.const_mul _) (hj.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,F.disintegrate _ hg hb]

end AHT.LowerBound.Replacement
