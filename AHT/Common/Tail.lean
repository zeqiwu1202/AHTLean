import AHT.Common.Transfer
import AHT.LowerBound.PrescribedBounds

/-! The fresh observation has a prescribed joint law of W and X. Its
outcome is independent and has the two-tail density used in Theorem 3.1. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {B τ r ω : ℝ}

def join (p : (Point d × X) × ℝ) : Model.Obs d X := (p.1.1,p.1.2,p.2)
def joint (z : Model.Obs d X) := (z.1,z.2.1)

theorem join_meas : Measurable (join (d := d) (X := X)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
theorem joint_meas : Measurable (joint (d := d) (X := X)) :=
  measurable_fst.prodMk measurable_snd.fst

namespace Fresh
open AHT.LowerBound.Replacement
variable (R : LowerBound.Replacement B τ r)
    (π : Measure (Point d × X)) [IsProbabilityMeasure π] (ho : ω ∈ Set.Ioo (0:ℝ) 1)

def channel (R : LowerBound.Replacement B τ r) (π : Measure (Point d × X))
    [IsProbabilityMeasure π] (ho : ω ∈ Set.Ioo (0:ℝ) 1) :
    Common.Replacement (Model.Obs d X) ω where
  tail := (π.prod (draw B τ r)).map join
  prob := by
    haveI := R.draw_probability
    exact Measure.isProbabilityMeasure_map join_meas.aemeasurable
  weight := ho

theorem joint_law : (channel R π ho).tail.map joint = π := by
  haveI := R.draw_probability
  change ((π.prod (draw B τ r)).map join).map joint = _
  rw [Measure.map_map joint_meas join_meas]
  change (π.prod (draw B τ r)).map Prod.fst = π
  rw [Measure.map_fst_prod,measure_univ,one_smul]

theorem integral {g : Model.Obs d X → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) :
    ∫ z, g z ∂(channel R π ho).tail = ∫ q, ∫ y, g (join (q,y)) ∂draw B τ r ∂π := by
  haveI := R.draw_probability
  change ∫ z, g z ∂(π.prod (draw B τ r)).map join = _
  rw [integral_map join_meas.aemeasurable hg.aestronglyMeasurable]
  apply integral_prod
  exact Integrable.of_bound (hg.comp join_meas).aestronglyMeasurable 1
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _)

def density : ObservationDensity (channel R π ho).tail r where
  toOutcomePdf := R.freshPdf d X
  disintegrate g hg hb := by
    haveI := R.draw_probability
    rw [integral R π ho hg hb,integral R π ho
      (meanY_meas (R.freshPdf d X).measurable hg) ((R.freshPdf d X).mean_bound hg hb)]
    apply integral_congr_ae
    filter_upwards with q
    change (∫ y, g (join (q,y)) ∂draw B τ r) =
      ∫ _u : ℝ, (∫ y, fresh B τ r y * g (join (q,y))) ∂draw B τ r
    rw [integral_const,probReal_univ,one_smul]
    rw [draw,integral_withDensity_eq_integral_toReal_smul₀
      (fresh_meas B τ r).ennreal_ofReal.aemeasurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (R.fresh_bounds _).1,smul_eq_mul]

theorem center (f : Candidates X B) (q : Point d × X) :
    ∫ y, (R.model d X).score f (join (q,y)) ∂draw B τ r = 0 := by
  haveI := R.draw_probability
  have he (y : ℝ) : (R.model d X).score f (join (q,y)) =
      (Set.Iic (f.val q.2)).indicator (1:ℝ → ℝ) y - τ := by
    by_cases hy : y ≤ f.val q.2 <;>
      simp [AHT.Design.score,AHT.Design.below,LowerBound.Replacement.model,design,join,hy]
  have hi : Integrable ((Set.Iic (f.val q.2)).indicator (1:ℝ → ℝ)) (draw B τ r) :=
    (integrable_const (μ := draw B τ r) (1:ℝ)).indicator measurableSet_Iic
  simp_rw [he]
  rw [integral_sub hi (integrable_const _),integral_indicator_one measurableSet_Iic,
    R.draw_mass measurableSet_Iic,R.fresh_cdf (f.property.2 _)]
  simp

theorem compatible {μ : Measure (Model.Obs d X)} (hw : π.map Prod.fst = μ.map Prod.fst) :
    Compatible (R.model d X) (channel R π ho) μ := by
  constructor
  · change (channel R π ho).tail.map (Prod.fst ∘ joint) = μ.map Prod.fst
    rw [← Measure.map_map measurable_fst joint_meas,joint_law,hw]
  intro f s hs
  have hm := hs.preimage (R.model d X).w_meas
  rw [← integral_indicator hm,integral R π ho (((R.model d X).score_meas f).indicator hm)
    (fun z => by
      by_cases hz : (R.model d X).w z ∈ s <;>
        simp [hz,(R.model d X).score_bound f])]
  apply integral_eq_zero_of_ae
  filter_upwards with q
  have he (y : ℝ) : (R.model d X).w (join (q,y)) = q.1 := rfl
  by_cases hq : q.1 ∈ s <;> simp [he,hq,center R f q]

end Fresh
end AHT.Common
