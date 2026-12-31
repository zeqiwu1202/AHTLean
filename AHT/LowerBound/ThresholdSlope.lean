import AHT.LowerBound.Density

/-! The derivative of the local clipped term has a version on a half-open
interval. The two tails have equal negative slopes in the parameter. -/
noncomputable section
open MeasureTheory Real
namespace AHT.LowerBound.Threshold
open Response

def clip (h a y : ℝ) := clipped h (2*a) y - a

def D (h a b c B y : ℝ) : ℝ :=
  c * b * ((Set.Ioc h (h + 2*a)).indicator 1 y -
    a * ((left B).indicator 1 y + (right B).indicator 1 y))

variable {h a b c B y : ℝ}

theorem clip_abs (ha : 0 ≤ a) (h y : ℝ) : |clip h a y| ≤ a := by
  rw [clip,clipped,abs_le]
  have hl : 0 ≤ min (max (y-h) 0) (2*a) := le_min (le_max_right _ _) (by positivity)
  constructor <;> linarith [min_le_right (max (y-h) 0) (2*a)]

theorem central_integrable (h a : ℝ) :
    Integrable ((Set.Ioc h (h + 2*a)).indicator (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    ((integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Set.Ioc_subset_Icc_self)

theorem tails_integrable (B : ℝ) :
    Integrable ((left B).indicator (1 : ℝ → ℝ)) volume ∧
    Integrable ((right B).indicator (1 : ℝ → ℝ)) volume :=
  ⟨(integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne),
   (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)⟩

theorem D_integrable (h a b c B : ℝ) : Integrable (D h a b c B) volume :=
  ((central_integrable h a).sub
    (((tails_integrable B).1.add (tails_integrable B).2).const_mul a)).const_mul _

theorem D_total (ha : 0 ≤ a) (h b c B : ℝ) : ∫ y, D h a b c B y = 0 := by
  obtain ⟨hl,hr⟩ := tails_integrable B
  have ht : Integrable (fun y => (left B).indicator (1:ℝ → ℝ) y + (right B).indicator 1 y)
      volume := hl.add hr
  unfold D
  rw [integral_const_mul,integral_sub (central_integrable h a) (ht.const_mul _),
    integral_const_mul, integral_add hl hr, integral_indicator_one measurableSet_Ioc,
    integral_indicator_one (show MeasurableSet (left B) from measurableSet_Icc),
    integral_indicator_one (show MeasurableSet (right B) from measurableSet_Icc),
    left_volume,right_volume,volume_real_Ioc, show h+2*a-h = 2*a by ring,
    max_eq_left (by positivity)]
  ring

theorem D_cdf (hy : y ∈ Set.Icc (-B) B) (ha : 0 ≤ a) (h b c : ℝ) :
    ∫ z in Set.Iic y, D h a b c B z = c * b * clip h a y := by
  obtain ⟨hl,hr⟩ := tails_integrable B
  have ht : Integrable (fun y => (left B).indicator (1:ℝ → ℝ) y + (right B).indicator 1 y)
      volume := hl.add hr
  have hc : Set.Iic y ∩ Set.Ioc h (h + 2*a) = Set.Ioc h (min y (h+2*a)) := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc,le_min_iff]
    tauto
  have he : Set.Iic y ∩ left B = left B :=
    Set.inter_eq_self_of_subset_right (fun _ hz => show _ ≤ y by linarith [hz.2,hy.1])
  have hf : Set.Iic y ∩ right B = ∅ := by
    ext z
    simp only [right, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.notMem_empty, iff_false]
    intro hz
    linarith [hz.1,hz.2.1,hy.2]
  unfold D
  rw [integral_const_mul,integral_sub (central_integrable h a).restrict (ht.restrict.const_mul _),
    integral_const_mul, integral_add hl.restrict hr.restrict, setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator (show MeasurableSet (left B) from measurableSet_Icc),
    setIntegral_indicator (show MeasurableSet (right B) from measurableSet_Icc), hc, he, hf]
  simp only [setIntegral_const, Pi.one_apply, smul_eq_mul, mul_one, left_volume, measureReal_empty,
    add_zero, volume_real_Ioc, clip, clipped]
  congr 2
  rcases le_total y (h+2*a) with h'|h'
  · rw [min_eq_left h',min_eq_left]
    exact max_le (by linarith) (by linarith)
  rw [min_eq_right h', min_eq_right (by linarith [le_max_left (y-h) 0])]
  simpa using ha

theorem D_abs (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : |b| ≤ 1/8) (h B : ℝ) :
    ∫ y, |D h a b c B y| ≤ c * a := by
  obtain ⟨hl,hr⟩ := tails_integrable B
  let u := (Set.Ioc h (h + 2*a)).indicator (1 : ℝ → ℝ)
  let v (y : ℝ) := (left B).indicator (1:ℝ → ℝ) y + (right B).indicator 1 y
  have hv : Integrable v volume := hl.add hr
  have hu : Integrable u volume := central_integrable h a
  have hi : Integrable (fun y => u y + a * v y) volume := hu.add (hv.const_mul _)
  have hn (S : Set ℝ) (y : ℝ) : 0 ≤ S.indicator (1:ℝ → ℝ) y := by
    by_cases h : y ∈ S <;> simp [h]
  refine (integral_mono (D_integrable h a b c B).abs (hi.const_mul (c * |b|)) ?_).trans ?_
  · intro y
    change |c * b * (u y - a * v y)| ≤ c * |b| * (u y + a * v y)
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : 0 ≤ v y := add_nonneg (hn _ _) (hn _ _)
    simpa only [abs_of_nonneg (show 0 ≤ u y from hn _ _),
      abs_of_nonneg (mul_nonneg ha ht)] using abs_sub (u y) (a * v y)
  rw [integral_const_mul,integral_add hu (hv.const_mul _), integral_const_mul]
  unfold u v
  rw [integral_add hl hr, integral_indicator_one measurableSet_Ioc,
    integral_indicator_one (show MeasurableSet (left B) from measurableSet_Icc),
    integral_indicator_one (show MeasurableSet (right B) from measurableSet_Icc),
    left_volume,right_volume,volume_real_Ioc, show h+2*a-h = 2*a by ring,
    max_eq_left (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hc ha),mul_nonneg hc ha]

end AHT.LowerBound.Threshold
