import AHT.LowerBound.Response

/-! The conditional density and the induced conditional moment. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.Response

def scale (τ V C : ℝ) : ℝ := min τ (1-τ) * min 1 V / (8*C)

def cdf (H : ℝ → ℝ) (τ c m y : ℝ) : ℝ := τ + c * (H y - m)

variable {τ V C c m B y : ℝ} {H : ℝ → ℝ}

theorem scale_pos (hτ : 0 < τ) (hτ' : τ < 1) (hV : 0 < V) (hC : 0 < C) :
    0 < scale τ V C := by
  have hm := sub_pos.mpr hτ'
  unfold scale
  positivity

theorem cdf_bound (hτ : 0 < τ) (hτ' : τ < 1) (hV : 0 < V) (hC : 0 < C)
    (hm : |m| ≤ C) (hy : |H y| ≤ C) :
    |cdf H τ (scale τ V C) m y - τ| ≤ min τ (1-τ)/4 := by
  rw [cdf, add_sub_cancel_left, abs_mul, abs_of_pos (scale_pos hτ hτ' hV hC)]
  have hb := (abs_sub _ _).trans (add_le_add hy hm)
  refine (mul_le_mul_of_nonneg_left hb (scale_pos hτ hτ' hV hC).le).trans ?_
  rw [scale, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hp := lt_min hτ (sub_pos.mpr hτ')
  have he := mul_le_mul_of_nonneg_left (min_le_left 1 V) (mul_pos hp hC).le
  linarith

theorem cdf_tail_bounds (hτ : 0 < τ) (hτ' : τ < 1) (hV : 0 < V) (hC : 0 < C)
    (hm : |m| ≤ C) (hy : |H y| ≤ C) :
    τ/2 ≤ cdf H τ (scale τ V C) m y ∧
    (1-τ)/2 ≤ 1 - cdf H τ (scale τ V C) m y := by
  obtain ⟨hl,hu⟩ := abs_le.mp (cdf_bound hτ hτ' hV hC hm hy)
  constructor <;> linarith [min_le_left τ (1-τ), min_le_right τ (1-τ)]

def left (B : ℝ) := Set.Icc (-B-2) (-B-1)
def right (B : ℝ) := Set.Icc (B+1) (B+2)

def density (H : ℝ → ℝ) (τ c m B y : ℝ) : ℝ :=
  c * (Set.Icc (-B) B).indicator (deriv H) y +
    (cdf H τ c m (-B) * (left B).indicator 1 y +
    (1 - cdf H τ c m B) * (right B).indicator 1 y)

theorem left_volume (B : ℝ) : volume.real (left B) = 1 := by
  rw [left, Real.volume_real_Icc, show -B-1-(-B-2) = 1 by ring, max_eq_left zero_le_one]

theorem right_volume (B : ℝ) : volume.real (right B) = 1 := by
  rw [right, Real.volume_real_Icc, show B+2-(B+1) = 1 by ring, max_eq_left zero_le_one]

private theorem integrable_interval (a b : ℝ) :
    Integrable ((Set.Icc a b).indicator (1 : ℝ → ℝ)) volume := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)

theorem center_integrable (hH : Regular H) (hB : 0 ≤ B) :
    Integrable ((Set.Icc (-B) B).indicator (deriv H)) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -B ≤ B)).mp
      (hH.ac (-B) B).intervalIntegrable_deriv)

theorem density_integrable (hH : Regular H) (hB : 0 ≤ B) :
    Integrable (density H τ c m B) volume :=
  ((center_integrable hH hB).const_mul c).add
    (((integrable_interval (-B-2) (-B-1)).const_mul (cdf H τ c m (-B))).add
      ((integrable_interval (B+1) (B+2)).const_mul (1 - cdf H τ c m B)))

private theorem density_terms (hH : Regular H) (hB : 0 ≤ B) (U : Set ℝ) :
    ∫ y in U, density H τ c m B y =
    c * (∫ y in U ∩ Set.Icc (-B) B, deriv H y) +
      (cdf H τ c m (-B) * volume.real (U ∩ left B) +
      (1-cdf H τ c m B) * volume.real (U ∩ right B)) := by
  have hi := ((center_integrable hH hB).const_mul c).restrict (s := U)
  have hl : Integrable (fun y => cdf H τ c m (-B) * (left B).indicator 1 y)
      (volume.restrict U) := ((integrable_interval _ _).const_mul _).restrict
  have hr : Integrable (fun y => (1 - cdf H τ c m B) * (right B).indicator 1 y)
      (volume.restrict U) := ((integrable_interval _ _).const_mul _).restrict
  have hs : Integrable (fun y => cdf H τ c m (-B) * (left B).indicator 1 y +
      (1 - cdf H τ c m B) * (right B).indicator 1 y) (volume.restrict U) := hl.add hr
  unfold density
  rw [integral_add hi hs, integral_add hl hr, integral_const_mul, integral_const_mul,
    integral_const_mul, setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator (show MeasurableSet (left B) from measurableSet_Icc),
    setIntegral_indicator (show MeasurableSet (right B) from measurableSet_Icc)]
  simp

theorem density_integral (hH : Regular H) (hB : 0 ≤ B) : ∫ y, density H τ c m B y = 1 := by
  have h := density_terms (τ := τ) (c := c) (m := m) hH hB Set.univ
  rw [Measure.restrict_univ, Set.univ_inter, Set.univ_inter, Set.univ_inter,
    hH.integral (by linarith : -B ≤ B), left_volume, right_volume] at h
  rw [h]
  unfold cdf
  ring

theorem density_cdf (hH : Regular H) (hy : y ∈ Set.Icc (-B) B) :
    ∫ z in Set.Iic y, density H τ c m B z = cdf H τ c m y := by
  have hb : 0 ≤ B := by linarith [hy.1, hy.2]
  have hc : Set.Iic y ∩ Set.Icc (-B) B = Set.Icc (-B) y := by
    ext t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hy.2⟩⟩
  have hl : Set.Iic y ∩ left B = left B :=
    Set.inter_eq_self_of_subset_right (fun _ h => show _ ≤ y by linarith [h.2, hy.1])
  have hr : Set.Iic y ∩ right B = ∅ := by
    ext t
    simp only [right, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.notMem_empty, iff_false]
    intro h
    linarith [h.1, h.2.1, hy.2]
  rw [density_terms hH hb, hc, hl, hr, hH.integral hy.1, left_volume, measureReal_empty]
  unfold cdf
  ring

theorem density_bounds (hH : Regular H) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hl : cdf H τ c m (-B) ∈ Set.Icc (0 : ℝ) 1)
    (hr : cdf H τ c m B ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    0 ≤ density H τ c m B y ∧ density H τ c m B y ≤ max 1 (3*c/2) := by
  have hm := le_max_left 1 (3*c/2)
  have hm' := le_max_right 1 (3*c/2)
  by_cases h : y ∈ Set.Icc (-B) B
  · have h₁ : y ∉ left B := fun h' => by linarith [h'.2, h.1]
    have h₂ : y ∉ right B := fun h' => by linarith [h'.1, h.2]
    simp only [density, Set.indicator_of_mem h, Set.indicator_of_notMem h₁,
      Set.indicator_of_notMem h₂, mul_zero, add_zero]
    exact ⟨mul_nonneg hc (hH.derivative y).1, by
      linarith [mul_le_mul_of_nonneg_left (hH.derivative y).2 hc]⟩
  by_cases h₁ : y ∈ left B
  · have h₂ : y ∉ right B := fun h' => by linarith [h'.1, h₁.2]
    simp only [density, Set.indicator_of_notMem h, Set.indicator_of_mem h₁,
      Set.indicator_of_notMem h₂, mul_zero, zero_add, add_zero, Pi.one_apply, mul_one]
    exact ⟨hl.1, hl.2.trans hm⟩
  by_cases h₂ : y ∈ right B
  · simp only [density, Set.indicator_of_notMem h, Set.indicator_of_notMem h₁,
      Set.indicator_of_mem h₂, mul_zero, zero_add, Pi.one_apply, mul_one]
    exact ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
  simp only [density, Set.indicator_of_notMem h, Set.indicator_of_notMem h₁,
    Set.indicator_of_notMem h₂, mul_zero, zero_add]
  exact ⟨le_rfl, zero_le_one.trans hm⟩


theorem cdf_mem (hτ : 0 < τ) (hτ' : τ < 1) (hV : 0 < V) (hC : 0 < C)
    (hm : |m| ≤ C) (hy : |H y| ≤ C) :
    cdf H τ (scale τ V C) m y ∈ Set.Icc 0 1 := by
  obtain ⟨hl,hr⟩ := cdf_tail_bounds hτ hτ' hV hC hm hy
  exact ⟨by linarith, by linarith⟩

section Centering

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {g : X → ℝ → ℝ} {h φ : X → ℝ}

theorem conditional_bound (hg : ∀ x, |g x (h x)| ≤ C) :
    |∫ x, g x (h x) ∂μ| ≤ C := by
  rw [← Real.norm_eq_abs]
  have h' := norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun x => g x (h x)) (C := C)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg x)
  simpa using h'

/-- At fixed w, take μ to be the conditional probability law of X.
Both integrals on the right are under that same normalized law. -/
theorem conditional_moment (τ c : ℝ) (hg : ∀ x, Regular (g x))
    (hφ : ∀ x, φ x ∈ Set.Icc (-B) B) (hi : Integrable (fun x => g x (φ x)) μ) :
    (∫ x, ((∫ y in Set.Iic (φ x), density (g x) τ c (∫ z, g z (h z) ∂μ) B y) - τ) ∂μ) =
      c * ((∫ x, g x (φ x) ∂μ) - ∫ x, g x (h x) ∂μ) := by
  simp only [density_cdf (hg _) (hφ _), cdf, add_sub_cancel_left]
  rw [integral_const_mul, integral_sub hi (integrable_const _)]
  simp

theorem npqiv (τ c : ℝ) (hg : ∀ x, Regular (g x))
    (hh : ∀ x, h x ∈ Set.Icc (-B) B) (hi : Integrable (fun x => g x (h x)) μ) :
    (∫ x, ((∫ y in Set.Iic (h x), density (g x) τ c (∫ z, g z (h z) ∂μ) B y) - τ) ∂μ) = 0 := by
  rw [conditional_moment τ c hg hh hi, sub_self, mul_zero]

end Centering

end AHT.LowerBound.Response
