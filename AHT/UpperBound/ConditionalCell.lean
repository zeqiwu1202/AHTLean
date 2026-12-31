import AHT.UpperBound.Entropy
import AHT.UpperBound.Overlap
import AHT.UpperBound.Dyadic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Uniform

/-! B.7, conditioning on a positive-mass weight cell. The strip bound
survives conditioning with no inverse cell probability in the constant. -/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace AHT.Empirical

def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def sign (e : Bool) : ℝ := if e then 1 else -1
theorem abs_sign (e : Bool) : |sign e| = 1 := by cases e <;> simp [sign]
theorem sign_meas : Measurable sign := measurable_of_finite _
theorem sign_zero : ∫ b, sign b ∂coin = 0 := by
  have hi : Integrable sign coin := (integrable_const (1:ℝ)).mono' sign_meas.aestronglyMeasurable
    (.of_forall fun b => by rw [Real.norm_eq_abs, abs_sign])
  rw [integral_fintype hi]
  simp [coin, Measure.real, sign]

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
    {B : ℝ}

theorem conditional_strip (F : D.ConditionalDensity μ B) (hb : 0 ≤ B)
    {S : Set Z} (hm : MeasurableSet[D.xwInfo] S) (hp : μ S ≠ 0)
    (b : Power.Bracket X) {η : ℝ} (hη : 0 ≤ η) (hw : b.Narrow η) :
    (cond μ S).real (D.strip b.lo b.hi) ≤ B * η := by
  have hm' := D.xwInfo_le _ hm
  have ht := D.strip_meas b.lo_meas b.hi_meas
  have hg : Measurable[D.xwInfo] (S.indicator (1 : Z → ℝ)) := by
    letI : MeasurableSpace Z := D.xwInfo
    exact measurable_one.indicator hm
  have h := F.weighted_strip b.lo_meas b.hi_meas hη hw hb
    hg ((integrable_const _).indicator hm')
    (indicator_nonneg (fun _ _ => zero_le_one))
  rw [← integral_indicator ht, indicator_indicator, integral_indicator_one (ht.inter hm'),
    integral_indicator_one hm', inter_comm] at h
  have hsp : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hp).symm
  apply le_of_mul_le_mul_right _ hsp
  rw [Measure.real, Measure.real, ← ENNReal.toReal_mul, cond_mul_eq_inter hm']
  exact h

variable (D)

def signedCell (q : Z → ℝ) (hm : Measurable q) (j : ℕ) : Signed (Z × Bool) X where
  x u := D.x u.1
  y u := D.Y u.1
  a u := sign u.2 * Dyadic.weight q j u.1
  τ := D.τ
  mx := D.x_meas.comp measurable_fst
  my := D.Y_meas.comp measurable_fst
  ma := (sign_meas.comp measurable_snd).mul ((Dyadic.weight_meas q hm j).comp measurable_fst)
  bounded u := by rw [abs_mul, abs_sign, one_mul]; exact Dyadic.weight_abs q _ _
  level := ⟨D.level.1.le, D.level.2.le⟩

theorem signedCell_zero (q : Z → ℝ) (hm : Measurable q) (j : ℕ) (f : X → ℝ) :
    ∫ u, (signedCell D q hm j).score f u ∂μ.prod coin = 0 := by
  let g (z : Z) := Dyadic.weight q j z * ((if D.Y z ≤ f (D.x z) then 1 else 0) - D.τ)
  have he : (signedCell D q hm j).score f = fun u => g u.1 * sign u.2 := by
    funext u
    simp only [Signed.score, signedCell, g]
    rw [mul_assoc, mul_comm (sign u.2)]
    congr 5
  rw [he, integral_prod_mul, sign_zero, mul_zero]

theorem signedCell_strip (F : D.ConditionalDensity μ B) (hb : 0 ≤ B)
    {q : Z → ℝ} (hm : Measurable[D.info] q) (j : ℕ) (hp : μ (Dyadic.cell q j) ≠ 0) :
    (signedCell D q (hm.mono D.info_le le_rfl) j).stripBound
      ((cond μ (Dyadic.cell q j)).prod coin) B := by
  haveI := cond_isProbabilityMeasure hp
  intro b _ η hη hw
  have he : (signedCell D q (hm.mono D.info_le le_rfl) j).strip b =
      (D.strip b.lo b.hi) ×ˢ (Set.univ : Set Bool) := by
    ext u
    simp [Signed.strip, signedCell, Design.strip]
  rw [he, Measure.real, Measure.prod_prod, measure_univ, mul_one]
  exact conditional_strip F hb (@Dyadic.cell_meas Z D.xwInfo q (hm.mono le_sup_right le_rfl) j)
    hp b hη hw

end AHT.Empirical
