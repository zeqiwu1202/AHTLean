import AHT.Power.LinearCriterion
import AHT.Power.Fluctuation
import AHT.Core.AdaptiveRate

/-! B.15, Step 3.1. The stopping level uses the raw K-dimensional event. -/
noncomputable section
namespace AHT.Power.Linear
open Real Filter

def width (n J δ : ℝ) := δ^2 / (√(J/n) * log n)
def charge (A Λ : ℝ) := 30*A*(fluctuationFactor Λ + 1)

structure Window (q Λ n J δ : ℝ) : Prop where
  logs : 1 ≤ log n
  lower : 16 * (log n)^3 ≤ J
  sixth : 16 * (log n)^6 ≤ J
  polynomial : δ ≤ n^(-(1/8:ℝ))
  square : J^2 ≤ n
  size : 2 * Λ ≤ √n
  small : √(J/n) * log n ≤ 1
  bias : δ ≤ √(J/n)
  rough : 1 < q → δ = n^(-1/(2+q))

variable {n J K q Λ δ m A L B D : ℝ}

theorem power_ratio (s : Scale q L n J δ) (W : Window q Λ n J δ) (hr : 1 < q) :
    n^(-1/(1+q)) ≤ √(J/n) * n^(-1/((1+q)*(2+q))) := by
  have hn := zero_lt_one.trans_le s.hn
  have hq := s.hq
  have h := W.bias
  rw [W.rough hr] at h
  refine le_trans (b := n^(-1/(2+q)) * n^(-1/((1+q)*(2+q)))) ?_
    (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← rpow_add hn]
  apply le_of_eq
  congr 1
  field_simp
  ring

theorem vector_rate (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (hk : 1 ≤ K) (hb : K ≤ Λ*J) :
    Empirical.vectorRate q n K ≤ √(J/n) := by
  have hn := zero_lt_one.trans_le s.hn
  have hq := s.hq
  have hj := zero_lt_one.trans_le s.hJ
  unfold Empirical.vectorRate
  split
  · have hJ : J ≤ √n := by simpa only [sqrt_sq hj.le] using sqrt_le_sqrt W.square
    have hK : 2*K ≤ n := by
      have hm := mul_le_mul W.size hJ hj.le (sqrt_nonneg _)
      rw [mul_self_sqrt hn.le] at hm
      linarith
    have hlog := log_le_log (by positivity : 0 < 2*K) hK
    have hpos := log_nonneg (by linarith : 1 ≤ 2*K)
    have hl := W.logs
    rw [← sqrt_sq (show 0 ≤ 1 + log n by linarith),← sqrt_mul (sq_nonneg _),← mul_div_assoc]
    apply sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hn.le
    have hh := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ 1+log n)
      (by linarith : 1+log n ≤ 2*log n) 2) hlog hpos (sq_nonneg _)
    linarith only [hh,W.lower,pow_nonneg (by linarith : 0 ≤ log n) 3]
  · by_cases h : q ≤ 1
    · calc
        _ ≤ n^(-(1/2:ℝ)) := rpow_le_rpow_of_exponent_le s.hn (by field_simp; linarith)
        _ = √(1/n) := by rw [one_div n,sqrt_eq_rpow,inv_rpow hn.le,rpow_neg hn.le]
        _ ≤ _ := sqrt_le_sqrt (div_le_div_of_nonneg_right s.hJ hn.le)
    exact (power_ratio s W (lt_of_not_ge h)).trans (mul_le_of_le_one_right (sqrt_nonneg _)
      (rpow_le_one_of_one_le_of_nonpos s.hn (div_nonpos_of_nonpos_of_nonneg
        (by norm_num) (by positivity))))

theorem vector_tail (s : Scale q L n J δ) (W : Window q Λ n J δ) (hjk : J ≤ K) :
    4*log n ≤ K ∧ exp (-K) ≤ (n^4)⁻¹ := by
  have hl := W.logs
  have hu : 4*log n ≤ J := by
    nlinarith [W.lower,mul_le_mul_of_nonneg_left (show 1 ≤ (log n)^2 by nlinarith) (by linarith : 0 ≤ log n)]
  refine ⟨hu.trans hjk,?_⟩
  have hn := zero_lt_one.trans_le s.hn
  rw [exp_neg,inv_le_inv₀ (exp_pos _) (by positivity),← log_le_iff_le_exp (by positivity),
    log_pow]
  norm_num
  exact hu.trans hjk

theorem raw_budget (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (hΛ : 0 < Λ) (hA : 0 < A) (hk : 1 ≤ K) (hb : K ≤ Λ*J) :
    30*A * (Net.fluctuation n K (K+K) + Empirical.vectorRate q n K)
      ≤ charge A Λ * √(J/n) := by
  have hn := zero_lt_one.trans_le s.hn
  unfold charge
  rw [mul_assoc (30*A),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (fluctuation_bound hn s.hJ hk hΛ hb W.square) (vector_rate s W hk hb)) (by positivity)

theorem width_bounds (s : Scale q L n J δ) (W : Window q Λ n J δ) :
    δ^2 ≤ width n J δ ∧ width n J δ ≤ δ / log n ∧
    width n J δ * √(J/n) = δ^2 / log n := by
  have hn := zero_lt_one.trans_le s.hn
  have hl := zero_lt_one.trans_le W.logs
  have hj := zero_lt_one.trans_le s.hJ
  have hd := s.hd
  unfold width
  refine ⟨(le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (sq_nonneg _) W.small),?_,?_⟩
  · rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by nlinarith [W.bias])) hl.le
  · field_simp

theorem width_log (s : Scale q L n J δ) (W : Window q Λ n J δ) :
    log (1 / width n J δ) ≤ 2 * log n := by
  have hn := zero_lt_one.trans_le s.hn
  have hp := (pow_le_pow_left₀ (by positivity) (inv_small s) 2).trans (width_bounds s W).1
  have he := (by positivity : 0 < (n⁻¹)^2).trans_le hp
  have hh := one_div_le_one_div_of_le (by positivity) hp
  rw [inv_pow,one_div (n^2)⁻¹,inv_inv] at hh
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) hh

theorem envelope_mono {r ε ε' : ℝ} (he : 0 < ε) (hh : ε ≤ ε') (p : ℝ) :
    envelope r ε' p ≤ envelope r ε p := by
  have he' := he.trans_le hh
  unfold envelope sumRate
  split
  · exact le_rfl
  next h =>
    split
    next h0 =>
      exact add_le_add_left (div_le_div_of_nonneg_right (log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) he hh)) (log_nonneg (by norm_num))) _
    next h0 =>
      have hp : p < 0 := lt_of_le_of_ne (not_lt.mp h) h0
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp.le) (by positivity))
        (sub_nonneg.mpr (one_le_rpow (by norm_num) (by linarith)))

def directionRate (q n J : ℝ) := log n / √n + (√J/n)^(1/(1+q))
def directionFactor (A Λ : ℝ) := A*(1+√Λ)

theorem scalar_rate (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (hk : 1 ≤ K) (hb : K ≤ Λ*J) :
    Empirical.scalarRate q n K ≤ directionRate q n J := by
  have hn := zero_lt_one.trans_le s.hn
  have hq := s.hq
  have hj := zero_lt_one.trans_le s.hJ
  have hl := W.logs
  have hl' := zero_lt_one.trans_le hl
  have hJ : J ≤ √n := by simpa only [sqrt_sq hj.le] using sqrt_le_sqrt W.square
  have hK : 2*K ≤ n := by
    have hm := mul_le_mul W.size hJ hj.le (sqrt_nonneg _)
    rw [mul_self_sqrt hn.le] at hm
    linarith
  have hlog := log_le_log (by positivity : 0 < 2*K) hK
  have hpos := log_nonneg (by linarith : 1 ≤ 2*K)
  unfold Empirical.scalarRate Empirical.correction directionRate
  split
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [neg_div,rpow_neg hn.le,← inv_rpow hn.le,← one_div]
    exact rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (one_le_sqrt.mpr s.hJ) hn.le) (by positivity)
  split
  next h =>
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [h,show (1:ℝ)+1 = 2 by norm_num,← sqrt_eq_rpow]
    rw [← sqrt_sq (show 0 ≤ 1 + log n by linarith),← sqrt_mul (sq_nonneg _),← mul_div_assoc]
    apply sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hn.le
    have hh := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ 1+log n)
      (by linarith : 1+log n ≤ 2*log n) 2) hlog hpos (sq_nonneg _)
    refine hh.trans ((le_sqrt (by positivity) hj.le).mpr ?_)
    linarith only [W.sixth]
  rw [one_mul,sqrt_div hpos]
  exact (div_le_div_of_nonneg_right (sqrt_le_iff.mpr ⟨hl'.le,hlog.trans (by nlinarith)⟩)
    (sqrt_nonneg n)).trans (le_add_of_nonneg_right (by positivity))

theorem direction_budget (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (hΛ : 0 < Λ) (hA : 0 < A) (hk : 1 ≤ K) (hb : K ≤ Λ*J) {t : ℝ} (ht : 1 ≤ t) :
    A*(Net.fluctuation n K t + Empirical.scalarRate q n K) ≤
    tailBound (directionFactor A Λ * directionRate q n J) (directionFactor A Λ / √n)
      (directionFactor A Λ * √J * log n / n) t := by
  have hn := zero_lt_one.trans_le s.hn
  have hl := zero_lt_one.trans_le W.logs
  have ht' := zero_lt_one.trans_le ht
  have hf : A ≤ directionFactor A Λ := le_mul_of_one_le_right hA.le
    (le_add_of_nonneg_right (sqrt_nonneg _))
  have hf' := hA.trans_le hf
  have hd : 0 ≤ directionRate q n J := by unfold directionRate; positivity
  have h1 := mul_le_mul (scalar_rate s W hk hb) hf hA.le hd
  have h2 := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ √t/√n)
  have h3 : √K ≤ (1+√Λ)*√J*log n := by
    refine (sqrt_le_sqrt hb).trans ?_
    rw [sqrt_mul hΛ.le]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (sqrt_nonneg _)).trans (le_mul_of_one_le_right (by positivity) W.logs)
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3 ht'.le) hn.le) hA.le
  unfold Net.fluctuation tailBound
  rw [sqrt_div ht'.le]
  unfold directionFactor at *
  simp only [div_eq_mul_inv] at h2 h4 ⊢
  linarith only [h1,h2,h4]

end AHT.Power.Linear
