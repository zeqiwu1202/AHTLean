import AHT.Core.Density

/-! Lemma B.6, weighted strip probabilities. The probability space and
the instrument dimension are arbitrary. -/
open MeasureTheory Filter Set
noncomputable section
namespace AHT.Design.ConditionalDensity
variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
    {B : ℝ} (F : D.ConditionalDensity μ B)

include F

theorem weighted_strip {l u : X → ℝ} (hl : Measurable l) (hu : Measurable u)
    {η : ℝ} (hη : 0 ≤ η) (hwidth : ∀ x, u x - l x ≤ η)
    (hB : 0 ≤ B) {g : Z → ℝ} (hmeas : Measurable[D.xwInfo] g)
    (hint : Integrable g μ) (hg : ∀ z, 0 ≤ g z) :
    ∫ z in D.strip l u, g z ∂μ ≤ B * η * ∫ z, g z ∂μ := by
  let i := (D.strip l u).indicator (fun _ => (1 : ℝ))
  have hi : Integrable i μ := (integrable_const _).indicator (D.strip_meas hl hu)
  have he : (D.strip l u).indicator g = g * i := by
    funext z
    by_cases h : z ∈ D.strip l u <;> simp [i, h]
  have hp := hint.indicator (D.strip_meas hl hu)
  rw [he] at hp
  have hx := condExp_mul_of_stronglyMeasurable_left hmeas.stronglyMeasurable hp hi
  rw [← integral_indicator (D.strip_meas hl hu), he, ← integral_condExp D.xwInfo_le,
    ← integral_const_mul]
  apply integral_mono_ae integrable_condExp (hint.const_mul _)
  filter_upwards [hx, F.strip_prob hl hu] with z hz hz'
  rw [hz, Pi.mul_apply, mul_comm (g z)]
  exact mul_le_mul_of_nonneg_right
    (hz'.2.trans (mul_le_mul_of_nonneg_left (max_le (hwidth _) hη) hB)) (hg z)

omit F in
private theorem mean_abs {v : Z → ℝ} (hv : MemLp v 2 μ)
    {d : ℝ} (hd : 0 ≤ d) (hs : ∫ z, v z ^ 2 ∂μ = d ^ 2) :
    ∫ z, |v z| ∂μ ≤ d := by
  have ha := (hv.integrable (by norm_num)).abs
  have hq := hv.integrable_sq
  let a := ∫ z, |v z| ∂μ
  have hp : 0 ≤ ∫ z, v z ^ 2 - (2*a) * |v z| + a^2 ∂μ := by
    apply integral_nonneg
    intro z
    change 0 ≤ _ - _ + _
    nlinarith [sq_nonneg (|v z|-a), sq_abs (v z)]
  have hi : Integrable (fun z => v z ^ 2 - (2*a) * |v z|) μ := hq.sub (ha.const_mul _)
  rw [integral_add hi (integrable_const _),
    integral_sub hq (ha.const_mul _), integral_const_mul, hs] at hp
  simp only [integral_const, probReal_univ, one_smul] at hp
  change 0 ≤ d ^ 2 - 2 * a * a + a ^ 2 at hp
  change a ≤ d
  nlinarith

theorem overlap {l u : X → ℝ} (hl : Measurable l) (hu : Measurable u)
    {η : ℝ} (hη : 0 ≤ η) (hwidth : ∀ x, u x - l x ≤ η) (hB : 0 ≤ B)
    {v : Z → ℝ} (hm : Measurable[D.info] v) (hv : MemLp v 2 μ)
    {d : ℝ} (hd : 0 ≤ d) (iso : ∫ z, v z ^ 2 ∂μ = d ^ 2) :
    (∫ z in D.strip l u, v z ^ 2 ∂μ) ≤ B * η * d ^ 2 ∧
    (∫ z in D.strip l u, |v z| ∂μ) ≤ B * η * d := by
  have hx : Measurable[D.xwInfo] v := hm.mono le_sup_right le_rfl
  constructor
  · rw [← iso]
    exact F.weighted_strip hl hu hη hwidth hB (hx.pow_const 2)
      hv.integrable_sq (fun _ => sq_nonneg _)
  · exact (F.weighted_strip hl hu hη hwidth hB (show Measurable[D.xwInfo] (fun z => |v z|) from continuous_abs.measurable.comp hx)
      (hv.integrable (by norm_num)).abs (fun _ => abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (mean_abs hv hd iso) (mul_nonneg hB hη))

end AHT.Design.ConditionalDensity
