import AHT.External.ChiSquare
import AHT.Size.StandaloneGamma

/-! Derivation of both Laurent--Massart bounds by tilting the chi-square density. -/

open MeasureTheory ProbabilityTheory Real Set
noncomputable section
namespace AHT.Size.GammaLaw

private theorem upper_ratio {u k z : ℝ} (hu : 0 < u) (hk : 0 < k)
    (hz : k*(1+2*u+2*u^2) ≤ z) :
    -(k/2)*log ((1+2*u+2*u^2)⁻¹) + ((1+2*u+2*u^2)⁻¹-1)*z/2 ≤ -(k*u^2) := by
  let a := 1+2*u+2*u^2
  have ha : 1 < a := by unfold a; nlinarith
  have h0 : 0 < a := by linarith
  have hl : log a ≤ 2*u := by
    apply (log_le_iff_le_exp h0).mpr
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2*u) 3)
    unfold a
    norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hr : a⁻¹ - 1 ≤ 0 := sub_nonpos.mpr (inv_lt_one_of_one_lt₀ ha).le
  rw [log_inv]
  have he : (a⁻¹-1)*(k*a) = k*(1-a) := by field_simp
  have hb := mul_le_mul_of_nonpos_left (show k*a ≤ z from hz) hr
  rw [he] at hb
  have hc := mul_le_mul_of_nonneg_left hl hk.le
  unfold a at hb hc
  linarith

private theorem lower_ratio {u k z : ℝ} (hu : 0 < u) (hk : 0 < k)
    (hz : z ≤ k*(1-2*u)) :
    -(k/2)*log (1+2*u) + (1+2*u-1)*z/2 ≤ -(k*u^2) := by
  have h : 2*u - 2*u^2 ≤ log (1+2*u) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ 2*u))
    apply (le_div_iff₀ (by positivity : 0 < 2*u+2)).mpr
    nlinarith [pow_pos hu 3]
  linarith [mul_le_mul_of_nonneg_left h hk.le,mul_le_mul_of_nonneg_left hz hu.le]

theorem concentration : AHT.External.LaurentMassart := by
  intro j hj x hx
  let k : ℝ := j
  have hk : 0 < k := Nat.cast_pos.mpr hj
  let u := √(k*x) / k
  have hu : 0 < u := by unfold u; positivity
  have h1 : k*u = √(k*x) := mul_div_cancel₀ _ hk.ne'
  have h2 : k*u^2 = x := by
    unfold u
    rw [div_pow,sq_sqrt (by positivity : 0 ≤ k*x)]
    field_simp
  constructor
  · apply tilt hk (by positivity : 0 < (1+2*u+2*u^2)⁻¹) (measurableSet_le
      measurable_const (by fun_prop))
    intro z hz
    change 2*√(k*x) + 2*x ≤ z-k at hz
    rw [← h2]
    exact upper_ratio hu hk (by linarith)
  · apply tilt hk (by positivity : 0 < 1+2*u) (measurableSet_le (by fun_prop)
      measurable_const)
    intro z hz
    change z-k ≤ -(2*√(k*x)) at hz
    rw [← h2]
    exact lower_ratio hu hk (by linarith)

end AHT.Size.GammaLaw
