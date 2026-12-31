import AHT.LowerBound.Resolution
import AHT.LowerBound.BoundaryRisk

/-! The choice of the resolution in the boundary experiment. -/
noncomputable section
open MeasureTheory Real Filter Topology
namespace AHT.LowerBound.Resolution

def width (s w : ℝ) := 2 * max s w + 1

def amplitude (s a : ℝ) (j : ℕ) := a * (j : ℝ) ^ (-s)

def attenuation (s w : ℝ) (j : ℕ) := 1/4 * (j : ℝ) ^ (-max (w - s) 0)

variable {s w a c : ℝ} {D j n : ℕ}

theorem amplitude_product (hj : 0 < j) (s w a : ℝ) :
    attenuation s w j * amplitude s a j = (a/4) * (j:ℝ)^(-max s w) := by
  unfold amplitude attenuation
  have he : -max (w-s) 0 + -s = -max s w := by
    rcases le_total s w with h|h
    · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h),neg_zero,zero_add]
  rw [← he,rpow_add (by positivity)]
  ring

theorem smooth_product (hj : 0 < j) (ha : 0 ≤ a) :
    attenuation s w j * amplitude s a j * (j:ℝ)^w ≤ a/4 := by
  rw [amplitude_product hj, mul_assoc, ← rpow_add (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  exact rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj)
    (by linarith [le_max_right s w])

theorem resolution_power (hj : 0 < j) (s w a : ℝ) :
    (attenuation s w j)^2 * (amplitude s a j)^2 / (32*j) =
      a^2 / (512 * (j:ℝ)^(width s w)) := by
  have hp : 0 < (j:ℝ) := by positivity
  rw [← mul_pow, amplitude_product hj, mul_pow, rpow_neg hp.le,
    width, rpow_add hp, rpow_one, mul_comm 2 (max s w), rpow_mul hp.le, rpow_two]
  ring

theorem sample_size_log (hD : 0 < D) (hw : 0 < w)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hx : 1 ≤ effective n) (hl : 1 ≤ log n) :
    let j := J D (width s w) n
    (n:ℝ) * ((attenuation s w j)^2 * (amplitude s a j)^2 / (32*j)) ≤ log n / 32 := by
  have hmax := hw.trans_le (le_max_right s w)
  have hb : 0 < width s w := by unfold width; positivity
  have hp := cells_pos D (width s w) (effective n)
  have hpow := cells_power hD hb hx
  have hh := (div_le_iff₀ (by linarith : 0 < log n)).mp hpow
  dsimp only [J]
  rw [resolution_power hp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hnum := mul_le_mul_of_nonneg_left (show a^2 ≤ 1 by nlinarith) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hnum,hh,Nat.cast_nonneg (α := ℝ) n]

theorem sample_size (hD : 0 < D) (hw : 0 < w)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hx : 1 ≤ effective n) (hl : 1 ≤ log n) :
    let j := J D (width s w) n
    (n:ℝ) * ((attenuation s w j)^2 * (amplitude s a j)^2 / (32*j)) ≤ L n / 128 :=
  (sample_size_log (s := s) hD hw ha ha₁ hx hl).trans (by linarith [(L_bounds hl).2.1])

def constant (D : ℕ) (s w a c : ℝ) : ℝ := c * (a/16) * ((2:ℝ)^D)^(-max s w) * (5^2)⁻¹

theorem constant_pos (D : ℕ) (s w : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 < constant D s w a c := by
  unfold constant
  positivity

theorem distance_lower (hD : 0 < D) (hw : 0 < w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 1 ≤ effective n) (hl : 1 ≤ log n) :
    let j := J D (width s w) n
    constant D s w a c * boundaryRate s w n ≤ c * attenuation s w j *
      delta (L n) * amplitude s a j := by
  have hmax := hw.trans_le (le_max_right s w)
  have hb : 0 < width s w := by unfold width; positivity
  have hp : 0 < J D (width s w) n := cells_pos _ _ _
  have hr := rate_le hD hb hmax.le hx
  have hd := mul_le_mul_of_nonneg_left
    (mul_le_mul hr (log_factor (k := 2) hl) (by positivity) (by positivity))
    (show 0 ≤ c * (a/16) by positivity)
  dsimp only
  rw [show c * attenuation s w (J D (width s w) n) * delta (L n) *
      amplitude s a (J D (width s w) n) =
      c * (attenuation s w (J D (width s w) n) * amplitude s a (J D (width s w) n)) *
      delta (L n) by ring, amplitude_product hp]
  unfold constant boundaryRate delta
  unfold width effective at *
  convert hd using 1 <;> ring

theorem distance_bounds (hD : 0 < D) (hw : 0 < w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 1 ≤ effective n) (hl : 1 ≤ log n) :
    let j := J D (width s w) n
    constant D s w a c * boundaryRate s w n ≤ c * attenuation s w j *
      delta (L n) * amplitude s a j ∧
    c * attenuation s w j * delta (L n) * amplitude s a j ≤
      c * (a/16) * ((4:ℝ)^2)⁻¹ * boundaryRate s w n := by
  refine ⟨distance_lower hD hw ha hc hx hl, ?_⟩
  have hmax := hw.trans_le (le_max_right s w)
  have hb : 0 < width s w := by unfold width; positivity
  have hp : 0 < J D (width s w) n := cells_pos _ _ _
  have hlog := zero_lt_one.trans_le hl
  have hr := rpow_le_rpow_of_nonpos (by positivity) (cells_bounds hD hb hx).1
    (neg_nonpos.mpr hmax.le)
  rw [← rpow_mul (by positivity), show 1 / width s w * -max s w =
    -max s w / width s w by ring] at hr
  have hi := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (L_bounds hl).2.1 2)
  rw [mul_pow,mul_inv] at hi
  have hd := mul_le_mul_of_nonneg_left (mul_le_mul hr hi (by positivity) (by positivity))
    (show 0 ≤ c * (a/16) by positivity)
  rw [show c * attenuation s w (J D (width s w) n) * delta (L n) *
      amplitude s a (J D (width s w) n) =
      c * (attenuation s w (J D (width s w) n) * amplitude s a (J D (width s w) n)) *
      delta (L n) by ring, amplitude_product hp]
  unfold boundaryRate delta
  unfold J at *
  unfold width effective at *
  convert hd using 1 <;> ring

theorem distance_scale (hD : 0 < D) (hw : 0 < w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 1 ≤ effective n) (hl : 1 ≤ log n) :
    let j := J D (width s w) n
    constant D s w a c * boundaryRate s w n ≤ c * attenuation s w j *
      delta (L n) * amplitude s a j := by
  exact (distance_bounds hD hw ha hc hx hl).1

end AHT.LowerBound.Resolution
