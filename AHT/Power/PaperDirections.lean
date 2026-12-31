import AHT.Power.PaperWidths

/-! Sharp normalization of the two vector bounds. Subpolynomial
growth alone would lose the logarithmic gains at the terminal scale. -/
namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology Blocks Empirical

variable {P : Parameters} {J : ℕ → ℕ} {K C : ℝ}

def factor (K q C : ℝ) := 10*thresholdConstant K q C

theorem full_bound {n j : ℕ} {t z q : ℝ} (hn : 0 < n)
    (hk : 0 < K) (hc : 1 ≤ C) (hz : 0 ≤ z) (ht : 0 ≤ t) (ht' : t ≤ 6*z^2)
    (hj : √j*z ≤ √n) (hs : scalarRate q n j ≤ z/√n) :
    0 ≤ fullBudget K q C n j t ∧ fullBudget K q C n j t ≤ factor K q C * √n * z := by
  have hp := thresholdConstant_pos hk hc q
  have hb := scalarRate_nonneg q hn j
  have hn' : 0 < (n:ℝ) := by positivity
  have h₁ : √(t/n) ≤ 3*z/√n := by
    rw [sqrt_div ht]
    exact div_le_div_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) (by positivity)
  have h₂ : √j*t/n ≤ 6*z/√n := by
    rw [div_le_div_iff₀ hn' (by positivity)]
    calc
      _ ≤ √j*(6*z^2)*√n := by gcongr
      _ = (√j*z)*(6*z*√n) := by ring
      _ ≤ √n*(6*z*√n) := by gcongr
      _ = _ := by nlinarith only [congrArg (fun x => 6*z*x) (sq_sqrt hn'.le)]
  unfold fullBudget Net.fluctuation
  refine ⟨by positivity,?_⟩
  have hu : √(t/n) + √j*t/n + scalarRate q n j ≤ 10*z/√n := by
    simp only [div_eq_mul_inv] at h₁ h₂ hs ⊢
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp.le) hn'.le).trans_eq ?_
  unfold factor
  field_simp
  rw [sq_sqrt hn'.le]

namespace grid
variable (hj : P.grid J)
include hj

theorem rough_full (V : InstrumentCount) (hq : 1 ≤ P.q) (hk : 0 < K) (hc : 1 ≤ C) :
    ∀ᶠ n in atTop, 0 ≤ fullBudget K P.q C n (V.count (J n)) (V.count (J n)+(V.count (J n):ℝ)) ∧
      fullBudget K P.q C n (V.count (J n)) (V.count (J n)+(V.count (J n):ℝ)) ≤ (factor K P.q C * (V.D+1)) * √n * √(J n) := by
  have h₀ : Growth P.R (-P.v/2+P.R.b/2) (fun n => (√(J n)/√n)⁻¹) := by
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    exact hj.lower.inv_root.mul (Growth.sample _).root
  have ht := (hj.scalar_rough V hq).eventually_le h₀
    (by change 3*P.q/2-(2+P.d)+(-P.v/2+(2+P.d)/2) < 0
        linarith [P.qd,P.hqv,P.hv]) (by
      filter_upwards [hj.pos,eventually_gt_atTop (0:ℕ)] with n h hn
      have hp : 0 < J n := h
      positivity)
  have hd := ((hj.count_upper V).scale (V.D+1)).sq.eventually_le (Growth.inv_sample _)
    (by linarith [P.twice_dim]) (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0)
  filter_upwards [ht,hd,hj.pos,eventually_gt_atTop (0:ℕ)] with n hh hd' hj' hn
  have hex : (J n:ℝ) ≤ V.count (J n) := by exact_mod_cast (V.extra _ hj').le
  have hp := V.pos
  rw [show factor K P.q C * (V.D+1) * √n * √(J n) =
    factor K P.q C * √n * ((V.D+1)*√(J n)) by ring]
  refine full_bound hn hk hc (by positivity) (by positivity) ?_ ?_ (hh.trans ?_)
  · rw [mul_pow,sq_sqrt (by positivity)]
    have ht' : 2*V.D ≤ 6 * (V.D+1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) (J n)),V.size _ hj']
  · refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hex) (by positivity)) (sqrt_nonneg _)) ?_
    rw [mul_left_comm,mul_self_sqrt (by positivity)]
    exact (le_sqrt (by positivity) (by positivity)).mpr hd'
  · exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by linarith)) (by positivity)

theorem smooth_full (V : InstrumentCount) (hq : P.q < 1) (hk : 0 < K) (hc : 1 ≤ C) :
    ∀ᶠ n in atTop, 0 ≤ fullBudget K P.q C n (V.count (J n)) (time n) ∧
      fullBudget K P.q C n (V.count (J n)) (time n) ≤ factor K P.q C * √n * √(log n) := by
  have ht := ((hj.count_upper V).scale 2).eventually_le (Growth.inv_sample _)
    (by linarith [P.twice_dim,P.vpos]) (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0)
  have hh := ((hj.count_upper V).mul P.log_n).eventually_le (Growth.inv_sample _)
    (by linarith [P.twice_dim,P.vpos]) (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0)
  filter_upwards [ht,hh,hj.pos,log_large.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with n ht' hh' hj' hl hn
  have hp : 0 < V.count (J n) := hj'.trans (V.extra _ hj').le
  refine full_bound hn hk hc (sqrt_nonneg _) (time_nonneg hn) ?_ ?_ ?_
  · rw [sq_sqrt hl.le,time]; linarith
  · rw [← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt hh'
  · rw [scalarRate,if_neg (not_lt.mpr hq.le),correction,if_neg hq.ne,one_mul,
      ← sqrt_div hl.le]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right (log_le_log (by positivity) ht') (by positivity))
end grid
end
end AHT.Power.Parameters
