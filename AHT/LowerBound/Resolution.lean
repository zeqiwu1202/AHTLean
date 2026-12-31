import AHT.Main.Lower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Dyadic resolution and logarithmic moment order. -/
noncomputable section
open Real Filter Topology
namespace AHT.LowerBound.Resolution

def level (D : ℕ) (b x : ℝ) := ⌈log x / (D * log 2 * b)⌉₊

def cells (D : ℕ) (b x : ℝ) : ℕ := 2 ^ (D * level D b x)

def effective (n : ℕ) : ℝ := n / log n

def J (D : ℕ) (b : ℝ) (n : ℕ) := cells D b (effective n)

def L (n : ℕ) := ⌈4 * log n⌉₊

variable {b x : ℝ} {D n : ℕ}

theorem cells_pos (D : ℕ) (b x : ℝ) : 0 < cells D b x := by
  unfold cells
  positivity

theorem cells_bounds (hD : 0 < D) (hb : 0 < b) (hx : 1 ≤ x) :
    x ^ (1/b) ≤ (cells D b x : ℝ) ∧
    (cells D b x : ℝ) < (2:ℝ)^D * x ^ (1/b) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have den : 0 < D * log 2 * b := by positivity
  have hmin := (div_le_iff₀ den).mp (show log x / (D * log 2 * b) ≤ (level D b x : ℝ)
    from Nat.le_ceil _)
  have hmax : (level D b x : ℝ) - 1 < log x / (D * log 2 * b) :=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hx) den.le))
  replace hmax := (lt_div_iff₀ den).mp hmax
  unfold cells
  push_cast
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hx₀, log_pow]
    push_cast
    field_simp
    linarith only [hmin]
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hx₀, log_pow, log_pow]
  push_cast
  field_simp
  linarith only [hmax]

theorem cells_power (hD : 0 < D) (hb : 0 < b) (hx : 1 ≤ x) :
    x ≤ (cells D b x : ℝ) ^ b := by
  have h := rpow_le_rpow (by positivity) (cells_bounds hD hb hx).1 hb.le
  rwa [← rpow_mul (by linarith : 0 ≤ x), div_mul_cancel₀ _ hb.ne', rpow_one] at h

theorem log_n_tendsto : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem effective_tendsto : Tendsto effective atTop atTop := by
  have ht : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (log_pos hx) (zero_lt_one.trans hx)
  simpa [Function.comp_def, effective] using
    ht.inv_tendsto_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem J_tendsto (hD : 0 < D) (hb : 0 < b) :
    Tendsto (fun n => (J D b n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ ((tendsto_rpow_atTop (by positivity : 0 < 1/b)).comp
    effective_tendsto)
  filter_upwards [effective_tendsto.eventually (eventually_ge_atTop 1)] with n hn
  exact (cells_bounds hD hb hn).1

theorem J_le (hD : 0 < D) (hb : 1 ≤ b) : ∀ᶠ n in atTop, (J D b n : ℝ) ≤ n := by
  have hb₀ := zero_lt_one.trans_le hb
  filter_upwards [effective_tendsto.eventually (eventually_ge_atTop 1),
    log_n_tendsto.eventually (eventually_ge_atTop (2^D))] with n hx hn
  have hl : 0 < log n := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^D) hn
  have h := rpow_le_rpow_of_exponent_le hx ((div_le_iff₀ hb₀).mpr
    (show (1:ℝ) ≤ 1 * b by simpa only [one_mul] using hb))
  rw [rpow_one] at h
  refine (cells_bounds hD hb₀ hx).2.le.trans ((mul_le_mul hn h (by positivity)
    hl.le).trans_eq ?_)
  rw [effective,mul_div_cancel₀ _ hl.ne']

theorem L_bounds (h : 1 ≤ log n) : 1 ≤ L n ∧ 4 * log n ≤ L n ∧ (L n : ℝ) ≤ 5 * log n := by
  have hl : 4 * log n ≤ L n := Nat.le_ceil _
  have hu : (L n : ℝ) < 4 * log n + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨by exact_mod_cast (show (1:ℝ) ≤ L n by linarith), hl, by linarith⟩

theorem tail (h : 1 ≤ log n) (hn : 0 < (n:ℝ)) :
    (n:ℝ)^2 ≤ (4:ℝ)^(L n + 1) := by
  have h4 : 1 ≤ log 4 := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)).mpr
    linarith [exp_one_lt_d9]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  nlinarith [(L_bounds h).2.1]

theorem total_tail (hD : 0 < D) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, J D b n * (1/(4:ℝ)^(L n + 1)) ≤ 1/n := by
  filter_upwards [J_le hD hb, log_n_tendsto.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0)]
    with n hj hl hn
  change 0 < (n:ℝ) at hn
  refine (mul_le_mul hj (one_div_le_one_div_of_le (by positivity) (tail hl hn))
    (by positivity) hn.le).trans_eq ?_
  field_simp

theorem convergence {r : ℕ → ℝ} (hD : 0 < D) (hb : 1 ≤ b)
    (h : ∀ᶠ n in atTop, 1 - Real.exp (-((J D b n : ℝ)/8)) - J D b n * (1/(4:ℝ)^(L n + 1)) ≤ r n)
    (hu : ∀ n, r n ≤ 1) : Tendsto r atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - Real.exp (-((J D b n : ℝ)/8)) - 1/n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((J_tendsto hD (zero_lt_one.trans_le hb)).atTop_div_const (by norm_num : (0:ℝ) < 8))))).sub
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (.of_forall hu)
  filter_upwards [h,total_tail hD hb] with n hn ht
  exact (sub_le_sub_left ht _).trans hn

theorem rate_le {u : ℝ} (hD : 0 < D) (hb : 0 < b) (hu : 0 ≤ u)
    (hx : 1 ≤ effective n) :
    ((2:ℝ)^D) ^ (-u) * effective n ^ (-u / b) ≤ (J D b n : ℝ) ^ (-u) := by
  have hp := cells_pos D b (effective n)
  have h := rpow_le_rpow_of_nonpos (by positivity) (cells_bounds hD hb hx).2.le
    (neg_nonpos.mpr hu)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by linarith : 0 ≤ effective n),
     show 1 / b * -u = -u / b by ring] at h
  exact h

theorem log_factor {k : ℕ} (h : 1 ≤ log n) :
    ((5:ℝ)^k)⁻¹ * (log n ^ k)⁻¹ ≤ ((L n : ℝ)^k)⁻¹ := by
  have hl : 1 ≤ L n := (L_bounds h).1
  rw [← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (L_bounds h).2.2 _)

end AHT.LowerBound.Resolution
