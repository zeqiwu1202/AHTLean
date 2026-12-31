import AHT.Common.Posterior
import AHT.Common.Tail

/-! A bounded conditional outcome density for the mixture, allowing mutually
singular distributions of the covariate pair. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {B τ r ω : ℝ}
variable {μ : Measure (Model.Obs d X)} {C : ℝ}
    {K : Replacement (Model.Obs d X) ω}

def conditionalMean (f g : Model.Obs d X → ℝ) (p : Point d × X) :=
  meanY f g (join (p,0))

theorem conditionalMean_meas {f g : Model.Obs d X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (conditionalMean f g) :=
  (meanY_meas hf hg).comp (join_meas.comp (measurable_id.prodMk measurable_const))

namespace Replacement
variable (K : Replacement (Model.Obs d X) ω) (μ : Measure (Model.Obs d X))

def source (ω : ℝ) (μ : Measure (Model.Obs d X)) := ENNReal.ofReal ω • μ.map joint
def target := ENNReal.ofReal (1-ω) • K.tail.map joint
def mixing := posterior (source (ω := ω) μ) K.target

theorem mixing_meas : Measurable (K.mixing μ) := posterior_meas _ _
theorem mixing_mem (p : Point d × X) : K.mixing μ p ∈ Set.Icc (0:ℝ) 1 := posterior_mem _ _ _

variable {K μ} (F : ObservationDensity μ C) (G : ObservationDensity K.tail r) (hr : r ≤ C)

def pdf (hr : r ≤ C) : OutcomePdf d X C where
  f z := K.mixing μ (joint z)*F.f z + (1-K.mixing μ (joint z))*G.f z
  measurable := by
    have hm := (K.mixing_meas μ).comp joint_meas
    exact (hm.mul F.measurable).add ((measurable_const.sub hm).mul G.measurable)
  bounds z := by
    obtain ⟨ha,hb⟩ := K.mixing_mem μ (joint z)
    have hc := sub_nonneg.mpr hb
    refine ⟨add_nonneg (mul_nonneg ha (F.bounds z).1) (mul_nonneg hc (G.bounds z).1),?_⟩
    calc
      _ ≤ K.mixing μ (joint z)*C + (1-K.mixing μ (joint z))*C :=
        add_le_add (mul_le_mul_of_nonneg_left (F.bounds z).2 ha)
          (mul_le_mul_of_nonneg_left ((G.bounds z).2.trans hr) hc)
      _ = _ := by ring
  integrable x w := ((F.integrable x w).const_mul (K.mixing μ (w,x))).add
    ((G.integrable x w).const_mul (1-K.mixing μ (w,x)))
  mass x w := by
    simp only [joint]
    rw [integral_add ((F.integrable x w).const_mul _) ((G.integrable x w).const_mul _),
      integral_const_mul,integral_const_mul,F.mass,G.mass]
    ring

theorem pdf_mean (hr : r ≤ C) {g : Model.Obs d X → ℝ} (hg : Measurable g)
    (hb : ∀ z, |g z| ≤ 1) (z : Model.Obs d X) :
    meanY (pdf F G hr).f g z = K.mixing μ (joint z)*meanY F.f g z +
      (1-K.mixing μ (joint z))*meanY G.f g z := by
  change (∫ y, (K.mixing μ (joint z)*F.f (outcome z y) +
    (1-K.mixing μ (joint z))*G.f (outcome z y))*g (outcome z y)) = _
  simp only [add_mul,mul_assoc]
  rw [integral_add ((F.mul_integrable hg hb z).const_mul _)
    ((G.mul_integrable hg hb z).const_mul _),integral_const_mul,integral_const_mul]
  rfl

variable [IsProbabilityMeasure μ]

def density (hr : r ≤ C) : ObservationDensity (K.law μ) C where
  toOutcomePdf := pdf F G hr
  disintegrate g hg hb := by
    let f := conditionalMean F.f g
    let b := conditionalMean G.f g
    let m := K.mixing μ
    have hf : Measurable f := conditionalMean_meas F.measurable hg
    have hb' : Measurable b := conditionalMean_meas G.measurable hg
    have hm : Measurable m := K.mixing_meas μ
    have hx : (K.law μ).map joint = source (ω := ω) μ + K.target := by
      rw [K.mixture,Measure.map_add _ _ joint_meas,Measure.map_smul,Measure.map_smul]
      rfl
    have hfi : Integrable f (source (ω := ω) μ + K.target) := by
      rw [← hx]
      exact Integrable.of_bound hf.aestronglyMeasurable 1
        (.of_forall fun x => by rw [Real.norm_eq_abs]; exact F.mean_bound hg hb (join (x,0)))
    have hbi : Integrable b (source (ω := ω) μ + K.target) := by
      rw [← hx]
      exact Integrable.of_bound hb'.aestronglyMeasurable 1
        (.of_forall fun x => by rw [Real.norm_eq_abs]; exact G.mean_bound hg hb (join (x,0)))
    haveI : IsFiniteMeasure (source (ω := ω) μ) := by
      constructor; rw [source,Measure.smul_apply,smul_eq_mul]; finiteness
    haveI : IsFiniteMeasure K.target := by
      constructor; rw [target,Measure.smul_apply,smul_eq_mul]; finiteness
    have hi := (hm.mul hf).add (((measurable_const (a := (1:ℝ))).sub hm).mul hb')
    simp_rw [pdf_mean F G hr hg hb]
    change _ = ∫ z, m (joint z)*f (joint z) + (1-m (joint z))*b (joint z) ∂K.law μ
    rw [← integral_map joint_meas.aemeasurable hi.aestronglyMeasurable,hx]
    rw [K.integral μ hg hb,F.disintegrate g hg hb,G.disintegrate g hg hb]
    refine Eq.trans ?_ (posterior_integral _ _ hfi hbi).symm
    rw [source,target,integral_smul_measure,integral_smul_measure,
      integral_map joint_meas.aemeasurable hf.aestronglyMeasurable,
      integral_map joint_meas.aemeasurable hb'.aestronglyMeasurable,
      ENNReal.toReal_ofReal K.weight.1.le,ENNReal.toReal_ofReal (sub_nonneg.mpr K.weight.2.le)]
    rfl

end Replacement
end AHT.Common
