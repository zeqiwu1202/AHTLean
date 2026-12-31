import AHT.Size.Grid
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Realization of the chi-square reference law using the Gamma distribution -/

open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace AHT.Size.GammaLaw

variable {a r s : ℝ}

theorem integrable (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) volume := by
  refine ⟨(measurable_gammaPDFReal _ _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (gammaPDFReal_nonneg ha hr))]
  change (∫⁻ x, gammaPDF a r x) < ⊤
  rw [lintegral_gammaPDF_eq_one ha hr]
  exact ENNReal.one_lt_top

theorem primitive (ha : 0 < a) (hr : 0 < r) :
    ⇑(cdf (gammaMeasure a r)) = fun x =>
      cdf (gammaMeasure a r) 0 + ∫ y in (0 : ℝ)..x, gammaPDFReal a r y := by
  have hi := integrable ha hr
  ext x
  rw [cdf_gammaMeasure_eq_integral ha hr, cdf_gammaMeasure_eq_integral ha hr,
    ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  ring

theorem cdf_deriv (ha : 0 < a) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (gammaMeasure a r)) (gammaPDFReal a r x) x := by
  have hc : ContinuousAt (gammaPDFReal a r) x := by
    have hv : ContinuousAt (fun y : ℝ => r ^ a / Gamma a * y ^ (a - 1) * exp (-(r * y))) x := by
      exact (continuousAt_const.mul
        ((continuousAt_id' x).rpow_const (Or.inl hx.ne'))).mul
          (by fun_prop)
    apply hv.congr
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (if_pos hy.le).symm
  rw [primitive ha hr]
  exact (intervalIntegral.integral_hasDerivAt_right (integrable ha hr).intervalIntegrable
    (stronglyMeasurable_gammaPDFReal _ _).stronglyMeasurableAtFilter hc).const_add _

theorem exists_quantile (ha : 0 < a) (hr : 0 < r) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ x, cdf (gammaMeasure a r) x = p := by
  let μ := gammaMeasure a r
  obtain ⟨u, hu⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp)).exists
  obtain ⟨v, hv⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp')).exists
  have hc : Continuous (cdf (gammaMeasure a r)) := by
    rw [primitive ha hr]
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun _ _ => (integrable ha hr).intervalIntegrable) _)
  exact intermediate_value_univ u v hc (show p ∈ Icc _ _ from ⟨hu.le, hv.le⟩)

def law (s : ℝ) := gammaMeasure (s^2 / 2) (1/2)

def survival (s t : ℝ) := 1 - cdf (law s) (s * (s + t))

def normalizer (s : ℝ) := log (s * ((1/2 : ℝ) ^ (s^2 / 2) / Gamma (s^2 / 2)))

theorem survival_deriv (hs : 0 < s) (t : ℝ) (ht : -s < t) :
    HasDerivAt (survival s) (-exp (logDensity s (normalizer s) t)) t := by
  have hx : 0 < s * (s + t) := mul_pos hs (by linarith)
  have ha : 0 < s ^ 2 / 2 := by positivity
  have hr : (0 : ℝ) < 1/2 := by norm_num
  have hd := ((cdf_deriv ha hr hx).comp t
    (((hasDerivAt_id' t).const_add s).const_mul s)).const_sub (1 : ℝ)
  convert hd using 1
  have hk : 0 < s * ((1/2 : ℝ) ^ (s ^ 2 / 2) / Gamma (s ^ 2 / 2)) := by positivity
  rw [logDensity, normalizer, exp_sub, exp_add, exp_log hk, mul_comm (_ - 1) (log _),
    ← rpow_def_of_pos hx, gammaPDFReal, if_pos hx.le, exp_neg,
    show (1/2 : ℝ) * (s * (s + t)) = s * (s + t) / 2 by ring]
  ring

theorem exists_critical (hs : 0 < s) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ t, survival s t = p := by
  obtain ⟨x, hx⟩ := exists_quantile (by positivity : 0 < s^2/2)
    (by norm_num : (0 : ℝ) < 1/2) (sub_pos.mpr hp') (by linarith : 1 - p < 1)
  refine ⟨x / s - s, ?_⟩
  rw [survival, law, add_sub_cancel, mul_div_cancel₀ _ hs.ne', hx]
  ring

def canonical (hs : 0 < s) : ChiSquare where
  s := s
  k := normalizer s
  tail := survival s
  critical := fun p => if h : 0 < p ∧ p < 1 then
    Classical.choose (exists_critical hs p h.1 h.2) else 0
  spos := hs
  nonneg t := sub_nonneg.mpr (cdf_le_one _ _)
  antitone := fun _ _ h => sub_le_sub_left
    (monotone_cdf _ (mul_le_mul_of_nonneg_left (add_le_add_right h s) hs.le)) _
  deriv := survival_deriv hs
  quantile := by
    intro p hp hp'
    rw [dif_pos (And.intro hp hp')]
    exact Classical.choose_spec (exists_critical hs p hp hp')

theorem probability (hs : 0 < s) : IsProbabilityMeasure (law s) :=
  isProbabilityMeasure_gammaMeasure (by positivity : 0 < s ^ 2 / 2) (by norm_num : (0:ℝ) < 1/2)

theorem tail_probability (hs : 0 < s) (t : ℝ) :
    (law s).real {x | t < (x - s ^ 2) / s} = (canonical hs).tail t := by
  letI := probability hs
  have he : {x | t < (x - s ^ 2) / s} = (Iic (s * (s + t)))ᶜ := by
    ext x
    simp only [mem_setOf, mem_compl_iff, mem_Iic, not_le, lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  rw [he, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  rfl

theorem band_probability (hs : 0 < s) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (law s).real {x | |(x - s ^ 2) / s - c| ≤ η} =
      (canonical hs).tail (c - η) - (canonical hs).tail (c + η) := by
  letI := probability hs
  letI : NoAtoms (law s) := noAtoms_withDensity _
  have he : {x | |(x - s ^ 2) / s - c| ≤ η} =
      Icc (s * (s + (c - η))) (s * (s + (c + η))) := by
    ext x
    simp only [mem_setOf, abs_le, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add,
      le_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hle : s * (s + (c - η)) ≤ s * (s + (c + η)) :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  rw [he, ← measureReal_congr Ioc_ae_eq_Icc, ← Iic_diff_Iic,
    measureReal_diff (Iic_subset_Iic.mpr hle) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real]
  simp only [canonical, survival]
  ring

/-- Direct distributional form of Laurent–Massart with J = s². -/
theorem laurent_massart (hs : 0 < s)
    (hu : ∀ x : ℝ, 0 < x →
      (law s).real {z | 2 * √(s ^ 2 * x) + 2 * x < z - s ^ 2} ≤ exp (-x))
    (hl : (law s).real (Iic (s ^ 2 - 2 * s)) ≤ exp (-1)) :
    LaurentMassart (canonical hs) := by
  letI := probability hs
  constructor
  · intro x hx
    change (canonical hs).tail (2 * √x + 2 * x / s) ≤ _
    rw [← tail_probability]
    have he : {z | 2 * √x + 2 * x / s < (z - s ^ 2) / s} =
        {z | 2 * √(s ^ 2 * x) + 2 * x < z - s ^ 2} := by
      ext z
      simp only [mem_setOf, lt_div_iff₀ hs, sqrt_mul (sq_nonneg _), sqrt_sq hs.le,
        add_mul, div_mul_cancel₀ _ hs.ne']
      constructor <;> intro h <;> linarith
    rw [he]
    exact hu x hx
  · change 1 - survival s (-2) ≤ _
    rw [survival, sub_sub_cancel, cdf_eq_real, show s * (s + -2) = s ^ 2 - 2 * s by ring]
    exact hl

/-- The band in B.9 as a closed event under the actual Gamma law. -/
theorem band_eq (hs : 0 < s) (p : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    Grid.band (canonical hs) p η =
      (law s).real {x | |(x - s ^ 2) / s - (canonical hs).critical p| ≤ η} :=
  (band_probability hs _ hη).symm

end AHT.Size.GammaLaw
