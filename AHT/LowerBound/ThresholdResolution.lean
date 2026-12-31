import AHT.LowerBound.ThresholdRisk
import AHT.LowerBound.BoundaryResolution

/-! A.5. Enlarge the dyadic grid by C₁ = 16^(1/(s+1)), with η fixed. -/
noncomputable section
open Real Filter Topology
namespace AHT.LowerBound.Threshold
open Resolution

variable {D n : ℕ} {s η c cD C a : ℝ}

def order (n : ℕ) := 2 * L n

def count (D : ℕ) (s : ℝ) (n : ℕ) := cells D (s+1) (16 * effective n)

def scale (D : ℕ) (s c η a : ℝ) := c * η * ((2:ℝ)^D)^(-s) * (16:ℝ)^(-s/(s+1)) * a / 10

def loss (D : ℕ) (s cD a : ℝ) (n : ℕ) :=
  4 * exp (-(2 * (cD*a/32)^2 * ((count D s n:ℝ) / (order n:ℝ)^2)))

theorem scale_pos (D : ℕ) (s : ℝ) (hc : 0 < c) (hη : 0 < η) (ha : 0 < a) :
    0 < scale D s c η a := by
  unfold scale
  positivity

theorem order_tendsto : Tendsto order atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply tendsto_atTop_mono' atTop _ log_n_tendsto
  filter_upwards [log_n_tendsto.eventually (eventually_ge_atTop 1)] with n hn
  change log n ≤ (order n : ℝ)
  unfold order
  push_cast
  linarith [(L_bounds hn).2.1]

theorem order_le (hl : 1 ≤ log n) : (order n : ℝ) ≤ 10 * log n := by
  unfold order
  push_cast
  linarith [(L_bounds hl).2.2]

theorem count_le (hD : 0 < D) (hs : 0 ≤ s) :
    ∀ᶠ n in atTop, (count D s n:ℝ) ≤ n := by
  filter_upwards [effective_tendsto.eventually (eventually_ge_atTop 1),
    log_n_tendsto.eventually (eventually_ge_atTop (2^D*16))] with n hx hn
  have hl : 0 < log n := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^D*16) hn
  have hx' : 1 ≤ 16 * effective n := by linarith
  have h := rpow_le_rpow_of_exponent_le hx' ((div_le_iff₀ (by positivity : 0 < s+1)).mpr
    (show (1:ℝ) ≤ 1 * (s+1) by linarith))
  rw [rpow_one] at h
  refine (cells_bounds hD (by positivity : 0 < s+1) hx').2.le.trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^D)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ effective n)).trans_eq ?_
  rw [effective,mul_div_cancel₀ _ hl.ne']

theorem loss_tendsto (hD : 0 < D) (hs : 0 ≤ s) (hcD : 0 < cD) (ha : 0 < a) :
    Tendsto (loss D s cD a) atTop (𝓝 0) := by
  let u := 1/(s+1)
  have hu : 0 < u := by unfold u; positivity
  have ht := ((isLittleO_log_rpow_rpow_atTop (2+u) hu).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : Tendsto (fun n : ℕ => log n ^ 2 / count D s n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => by positivity)
    filter_upwards [effective_tendsto.eventually (eventually_ge_atTop 1),
      log_n_tendsto.eventually (eventually_gt_atTop 0)] with n hx hl
    change 0 < log n at hl
    change log n ^ 2 / count D s n ≤ log n ^ (2 + u) / (n:ℝ)^u
    have hpow : effective n ^ u ≤ (count D s n : ℝ) :=
      (rpow_le_rpow (by linarith : 0 ≤ effective n)
        (show effective n ≤ 16*effective n by linarith) hu.le).trans
        (cells_bounds hD (by positivity : 0 < s+1) (by linarith : 1 ≤ 16 * effective n)).1
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow).trans_eq ?_
    rw [effective, div_rpow (by positivity) hl.le, rpow_add hl, rpow_two,
      div_div_eq_mul_div]
  have hu' : Tendsto (fun n => (order n:ℝ)^2 / (count D s n:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h100 := hh.const_mul 100
      rw [mul_zero] at h100
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h100
        (.of_forall fun _ => by positivity)
      filter_upwards [log_n_tendsto.eventually (eventually_ge_atTop 1)] with n hl
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by nlinarith [pow_le_pow_left₀ (by positivity) (order_le hl) 2]) (by positivity)
    · filter_upwards [order_tendsto.eventually (eventually_gt_atTop 0)] with n hn
      have hp : 0 < count D s n := cells_pos _ _ _
      exact Set.mem_Ioi.mpr (by positivity)
  have ht' := hu'.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n => ((order n:ℝ)^2 / (count D s n:ℝ))⁻¹) atTop atTop at ht'
  simp only [inv_div] at ht'
  have hm := ht'.const_mul_atTop (by positivity : 0 < 2 * (cD*a/32)^2)
  simpa only [mul_zero] using
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul 4

theorem gap_le {Q : Pair (order n)} (ha : 0 < a) (hl : 1 ≤ log n)
    (hq : a / order n ≤ Q.Δ) : a / (10 * log n) ≤ Q.Δ := by
  have h : 0 < order n := Nat.mul_pos (by decide) (L_bounds hl).1
  exact (div_le_div_of_nonneg_left ha.le (by positivity) (order_le hl)).trans hq

theorem exceptional {Q : Pair (order n)} (hD : 0 < cD) (ha : 0 < a) (hl : 1 ≤ log n)
    (hq : a / order n ≤ Q.Δ) (D : ℕ) (s : ℝ) :
    4 * exp (-2 * count D s n * (Q.radius cD)^2) ≤ loss D s cD a n := by
  have ho : 0 < order n := Nat.mul_pos (by decide) (L_bounds hl).1
  have hr : cD * (a / order n)/32 ≤ Q.radius cD :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hD.le) (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply exp_le_exp.mpr
  rw [show cD * (a / order n)/32 = (cD*a/32)/order n by ring] at hr
  have hh := pow_le_pow_left₀ (by positivity) hr 2
  rw [div_pow] at hh
  refine (mul_le_mul_of_nonpos_left hh (show -2 * (count D s n:ℝ) ≤ 0 by exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans_eq ?_
  ring

theorem amplitude_order (hD : 0 < D) (hs : 0 ≤ s) (hη : 0 < η)
    (hx : 1 ≤ effective n) (hl : 1 ≤ log n) :
    η * ((2:ℝ)^D)^(-s) * (16:ℝ)^(-s/(s+1)) / 10 * thresholdRate s n ≤
      amplitude s η (count D s n) / order n ∧
    amplitude s η (count D s n) / order n ≤
      η * (16:ℝ)^(-s/(s+1)) / 8 * thresholdRate s n := by
  have hj := cells_pos D (s+1) (16 * effective n)
  have hx' : 1 ≤ 16 * effective n := by linarith
  have hp := rpow_le_rpow_of_nonpos (by positivity)
    (cells_bounds hD (by positivity : 0 < s+1) hx').2.le (neg_nonpos.mpr hs)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by linarith : 0 ≤ 16 * effective n),
    show 1/(s+1) * -s = -s/(s+1) by ring, mul_rpow (by norm_num : (0:ℝ) ≤ 16)
      (by linarith : 0 ≤ effective n)] at hp
  have hlog := zero_lt_one.trans_le hl
  have ho : 0 < order n := Nat.mul_pos (by decide) (L_bounds hl).1
  have ho' : 8 * log n ≤ (order n:ℝ) := by
    unfold order
    push_cast
    linarith [(L_bounds hl).2.1]
  have hr := rpow_le_rpow_of_nonpos (by positivity)
    (cells_bounds hD (by positivity : 0 < s+1) hx').1 (neg_nonpos.mpr hs)
  rw [← rpow_mul (by positivity), show 1/(s+1) * -s = -s/(s+1) by ring,
    mul_rpow (by norm_num : (0:ℝ) ≤ 16) (by positivity)] at hr
  have h₁ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp hη.le)
    (by positivity) (order_le hl)
  have h₂ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr hη.le)
    (by positivity) ho'
  unfold thresholdRate amplitude count
  unfold effective at *
  constructor
  · convert h₁ using 1; ring
  · convert h₂ using 1; ring

theorem distance_scale {Q : Pair (order n)} (hD : 0 < D) (hs : 0 ≤ s)
    (hc : 0 < c) (hη : 0 < η) (ha : 0 < a) (hx : 1 ≤ effective n) (hl : 1 ≤ log n)
    (hq : a / order n ≤ Q.Δ) :
    scale D s c η a * thresholdRate s n ≤ c * amplitude s η (count D s n) * Q.Δ := by
  have h := mul_le_mul_of_nonneg_left (amplitude_order hD hs hη hx hl).1
    (show 0 ≤ c*a by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq
    (show 0 ≤ c * amplitude s η (count D s n) by unfold amplitude; positivity))
  unfold scale
  convert h using 1 <;> ring

theorem sample_size (hD : 0 < D) (hs : 0 ≤ s) (hC : C * η ≤ 1)
    (hx : 1 ≤ effective n) (hl : 1 ≤ log n) :
    let j := count D s n
    (n:ℝ) * (C * amplitude s η j / j) ≤ order n/(16 * Real.exp 1) := by
  let j := count D s n
  have hj : 0 < j := cells_pos _ _ _
  have hj' : 0 < (j:ℝ) := by positivity
  have he : 16 * effective n ≤ (j:ℝ)^(s+1) := cells_power hD (by positivity) (by linarith)
  rw [effective, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < log n), rpow_add hj', rpow_one] at he
  have ho : 8 * log n ≤ (order n:ℝ) := by
    unfold order
    push_cast
    linarith [(L_bounds hl).2.1]
  refine le_trans (b := (order n:ℝ)/128) ?_
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Real.exp_one_lt_three]))
  change (n:ℝ) * (C * amplitude s η j / j) ≤ order n/128
  rw [amplitude,rpow_neg hj'.le]
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left ho (show 0 ≤ (j:ℝ)^s * j by positivity)]

end AHT.LowerBound.Threshold
