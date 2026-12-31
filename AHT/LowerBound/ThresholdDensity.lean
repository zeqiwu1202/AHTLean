import AHT.LowerBound.ThresholdSlope

/-! Conditional density and CDF for x in a local structural cell. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.Threshold
open Response

variable {a c b h B m t τ : ℝ}

theorem D_zero (h b c B y : ℝ) : D h 0 b c B y = 0 := by simp [D]

theorem clip_zero (h y : ℝ) : clip h 0 y = 0 := by
  simp [clip, clipped]

def localMap (h a b t y : ℝ) := y - h + t * b * clip h a y

theorem local_endpoints (ha : 0 ≤ a) (hl : -B ≤ h) (hr : h + 2*a ≤ B) :
    clip h a (-B) = -a ∧ clip h a B = a := by
  constructor
  · rw [clip,clipped,max_eq_right (by linarith),min_eq_left (by positivity),zero_sub]
  rw [clip,clipped,max_eq_left (by linarith),min_eq_right (by linarith)]
  ring

theorem local_size (ha : 0 ≤ a) (hl : -B ≤ h) (hr : h + 2*a ≤ B) (hb : |b| ≤ 1/8)
    (ht : |t| ≤ 1) {y : ℝ} (hy : |y| ≤ B) : |localMap h a b t y| ≤ 3 * B := by
  have hp := mul_le_of_le_one_left (abs_nonneg b) ht
  have hu : |t*b| ≤ 1 := by rw [abs_mul]; linarith
  have hclip := mul_le_of_le_one_left (abs_nonneg (clip h a y)) hu
  rw [localMap]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hh : |h| ≤ B := abs_le.mpr ⟨hl, by linarith⟩
  linarith [clip_abs ha h y,abs_sub y h]

theorem local_cdf (ha : 0 ≤ a) {y : ℝ} (hy : y ∈ Set.Icc (-B) B) :
    (∫ z in Set.Iic y, density (fun u => u-h) τ c m B z + t * D h a b c B z) =
      cdf (localMap h a b t) τ c m y := by
  have hp : 0 ≤ B := by linarith [hy.1,hy.2]
  rw [integral_add (density_integrable (regular_linear h) hp).restrict
    ((D_integrable h a b c B).restrict.const_mul t), integral_const_mul, D_cdf hy ha,
    density_cdf (regular_linear h) hy]
  unfold cdf localMap
  ring

theorem local_bounds (ha : 0 ≤ a) (hl : -B ≤ h) (hr : h + 2*a ≤ B) (hb : |b| ≤ 1/8)
    (ht : |t| ≤ 1) (hc : 0 ≤ c)
    (h₁ : cdf (localMap h a b t) τ c m (-B) ∈ Set.Icc (0:ℝ) 1)
    (h₂ : cdf (localMap h a b t) τ c m B ∈ Set.Icc (0:ℝ) 1) (y : ℝ) :
    density (fun u => u-h) τ c m B y + t * D h a b c B y ∈ Set.Icc 0 (max 1 (3*c/2)) := by
  obtain ⟨he,hf⟩ := local_endpoints ha hl hr
  have hm := le_max_left 1 (3*c/2)
  have hm' := le_max_right 1 (3*c/2)
  have hu : |t*b| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hb
  by_cases hy : y ∈ Set.Icc (-B) B
  · have hL : y ∉ left B := fun h' => by linarith [h'.2,hy.1]
    have hR : y ∉ right B := fun h' => by linarith [h'.1,hy.2]
    have hd : deriv (fun u => u-h) y = 1 := ((hasDerivAt_id' y).sub_const h).deriv
    have hT : |t*b * (Set.Ioc h (h+2*a)).indicator (1:ℝ → ℝ) y| ≤ 1/8 := by
      by_cases hi : y ∈ Set.Ioc h (h+2*a)
      · simpa [hi] using hu
      simp [hi]
    obtain ⟨ha',hb'⟩ := abs_le.mp hT
    simp only [density,D,Set.indicator_of_mem hy,Set.indicator_of_notMem hL,
      Set.indicator_of_notMem hR, hd, mul_one,mul_zero,add_zero,sub_zero,Set.mem_Icc]
    constructor <;> linarith [mul_le_mul_of_nonneg_left ha' hc,
      mul_le_mul_of_nonneg_left hb' hc]
  have hi : y ∉ Set.Ioc h (h+2*a) := fun hz => hy ⟨hl.trans hz.1.le,hz.2.trans hr⟩
  by_cases hL : y ∈ left B
  · have hR : y ∉ right B := fun h' => by linarith [h'.1,hL.2]
    simp only [density,D,Set.indicator_of_notMem hy,Set.indicator_of_mem hL,
      Set.indicator_of_notMem hR, Set.indicator_of_notMem hi,Pi.one_apply, mul_one,
      mul_zero,add_zero,zero_add,Set.mem_Icc]
    unfold cdf localMap at h₁
    rw [he] at h₁
    unfold cdf
    constructor <;> linarith [h₁.1,h₁.2]
  by_cases hR : y ∈ right B
  · simp only [density,D,Set.indicator_of_notMem hy,Set.indicator_of_mem hR,
      Set.indicator_of_notMem hL, Set.indicator_of_notMem hi,Pi.one_apply, mul_one,
      mul_zero,zero_add,Set.mem_Icc]
    unfold cdf localMap at h₂
    rw [hf] at h₂
    unfold cdf
    constructor <;> linarith [h₂.1,h₂.2]
  simp [density,D,hy,hL,hR,hi]

end AHT.LowerBound.Threshold
