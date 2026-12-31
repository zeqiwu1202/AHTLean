import AHT.LowerBound.BoundaryResolution
import AHT.LowerBound.DenseRisk

/-! Choice of the paired-sign resolution and amplitude. -/
noncomputable section
open Real Filter
namespace AHT.LowerBound.Dense
open Resolution

variable {D n : ℕ} {s w η η₀ b c : ℝ}

def count (D : ℕ) (w : ℝ) (n : ℕ) := cells D (4*w+1) ((n:ℝ)^2)

def scale (D : ℕ) (w c η : ℝ) := c * η / 8 * ((2:ℝ)^D)^(-w)

theorem scale_pos (D : ℕ) (w : ℝ) (hc : 0 < c) (hη : 0 < η) : 0 < scale D w c η := by
  unfold scale
  positivity

theorem pairable (hD : 0 < D) (hw : 0 < w) (hn : 1 < (n:ℝ)) :
    ∃ K, Nonempty (Fin K × Bool ≃ Fin (count D w n)) := by
  have hl : 0 < level D (4*w+1) ((n:ℝ)^2) := by
    unfold level
    apply Nat.ceil_pos.mpr
    have hh : 0 < log 2 := log_pos (by norm_num)
    exact div_pos (log_pos (by nlinarith)) (by positivity)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hD hl).ne'
  refine ⟨2^k,⟨Fintype.equivOfCardEq ?_⟩⟩
  unfold count cells
  rw [hk,pow_succ]
  simp

def chosenHeight (η₀ b C : ℝ) : ℝ :=
  min (η₀/2) ((256 * log (1+b^2) / C^2) ^ ((1:ℝ)/4))

theorem small_amplitude_tail {C : ℝ} (hη : 0 < η₀) (hb : 0 < b) (hC : 0 < C) :
    let η := chosenHeight η₀ b C
    0 < η ∧ η ≤ η₀ ∧ exp (C^2 * η^4/256) ≤ 1 + b^2 := by
  have hl := log_pos (show 1 < 1+b^2 by nlinarith)
  let u := (256 * log (1+b^2) / C^2) ^ ((1:ℝ)/4)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨lt_min (by positivity) hu, (min_le_left _ _).trans (by linarith), ?_⟩
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 256), ← le_div_iff₀' (by positivity)]
  apply le_trans (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 4)
  rw [← rpow_mul_natCast (by positivity)]
  norm_num
  rw [mul_comm]

theorem tv_amplitude {C γ : ℝ} (hη : 0 < η₀) (hγ : γ < 1) (hC : 0 < C) :
    let η := chosenHeight η₀ ((1-γ)/2) C
    (1/2:ℝ) * √(exp (C^2 * η^4/256) - 1) ≤ (1-γ)/4 := by
  have hb : 0 < (1-γ)/2 := by linarith
  have h := (small_amplitude_tail hη hb hC).2.2
  have hs := Real.sqrt_le_iff.mpr ⟨hb.le, sub_le_iff_le_add'.mpr h⟩
  dsimp only
  linarith

theorem small_amplitude (hη : 0 < η₀) (hb : 0 < b) :
    ∃ η, 0 < η ∧ η ≤ η₀ ∧ exp (η^4/256) ≤ 1 + b^2 := by
  refine ⟨chosenHeight η₀ b 1, ?_⟩
  simpa using small_amplitude_tail hη hb one_pos

theorem sample_size (hD : 0 < D) (hw : 0 < w) (hs : s ≤ w) (hn : 1 ≤ (n:ℝ)) (η : ℝ) :
    let j := count D w n
    (n:ℝ)^2 * (attenuation s w j * amplitude s η j)^4 / j ≤ η^4/256 := by
  let j := count D w n
  have hj : 0 < j := cells_pos _ _ _
  have hj' : 0 < (j:ℝ) := by positivity
  have he : (n:ℝ)^2 ≤ (j:ℝ)^(4*w+1) :=
    cells_power hD (by positivity) (by nlinarith)
  have hid : (j:ℝ)^(4*w+1) = ((j:ℝ)^w)^4 * (j:ℝ) := by
    rw [rpow_add hj',rpow_one,mul_comm 4 w,rpow_mul hj'.le]
    norm_num
  change (n:ℝ)^2 * (attenuation s w j * amplitude s η j)^4 / j ≤ η^4/256
  rw [amplitude_product hj, max_eq_right hs, rpow_neg hj'.le]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity)) hj'.le)
  rw [hid]
  field_simp
  ring_nf
  exact le_rfl

theorem rate_le (hD : 0 < D) (hw : 0 < w) (hs : s ≤ w)
    (hn : 1 ≤ (n:ℝ)) (hc : 0 < c) (hη : 0 < η) :
    let j := count D w n
    2 * scale D w c η * denseRate w n ≤ c * attenuation s w j * amplitude s η j := by
  let j := count D w n
  have hj : 0 < j := cells_pos _ _ _
  have hx : 1 ≤ (n:ℝ)^2 := by nlinarith
  have hh : (j:ℝ) < (2:ℝ)^D * ((n:ℝ)^2)^((1:ℝ)/(4*w+1)) :=
    (cells_bounds hD (by positivity) hx).2
  have hh' := rpow_le_rpow_of_nonpos (by positivity) hh.le (neg_nonpos.mpr hw.le)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
    ← rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) n) 2] at hh'
  norm_num only [Nat.cast_ofNat] at hh'
  rw [show 2 * (1 / (4*w+1) * -w) = -2 * w / (4*w+1) by ring] at hh'
  dsimp only
  rw [mul_assoc c,amplitude_product hj,max_eq_right hs]
  unfold scale denseRate
  convert mul_le_mul_of_nonneg_left hh' (show 0 ≤ c * (η/4) by positivity) using 1 <;> ring

end AHT.LowerBound.Dense
