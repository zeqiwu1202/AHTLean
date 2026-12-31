import AHT.Power.PaperWidths
import AHT.Power.LinearWindow

/-! Entropy and chaining at the rounded terminal widths of Lemma B.16. -/

namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology

variable {P : Parameters} {J L : ℕ → ℕ} {c : ℝ}

theorem sample_log (P : Parameters) {n : ℕ} (hn : 0 < n) :
    0 ≤ log n + (2+P.q)*log (P.δ n) := by
  have hp := P.hq
  have h := Real.log_le_log (rpow_pos_of_pos (by positivity : 0 < (n:ℝ))
    (-1/(2+P.q))) (show (n:ℝ)^(-1/(2+P.q)) ≤ P.δ n by
      rw [P.rate_eq]; exact (le_max_right _ _).trans (le_max_left _ _))
  rw [log_rpow (by positivity)] at h
  field_simp at h
  linarith

theorem rough_sample_log (P : Parameters) (hq : 1 ≤ P.q) :
    ∀ᶠ n : ℕ in atTop, log n + (2+P.q)*log (P.δ n) = 0 := by
  have hv := P.vpos
  let s : Smoothness := ⟨1/P.v,P.q,by
    rw [lt_div_iff₀ hv]; linarith [P.hv],P.hq.le,P.hqv.le.trans P.hv.le⟩
  have hs : s.q < 1/s.w := by simpa [s] using P.hqv
  filter_upwards [Linear.rough_equality s hs hq,eventually_gt_atTop (0:ℕ)] with n he hn
  rw [s.finite P.hq n] at he
  change P.δ n = (n:ℝ)^(-1/(2+P.q)) at he
  rw [he, log_rpow (by positivity)]
  have hp := P.hq
  field_simp
  ring

def logPower (P : Parameters) (r a : ℝ) (n : ℕ) := (log n)^r * P.δ n^a

theorem logPower_limit (P : Parameters) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (C : ℝ) :
    Tendsto (fun n => C*P.logPower r a n) atTop (𝓝 0) :=
  (((P.log_n.rpow hr).mul (P.δ_upper.rpow ha)).scale C).vanish (by linarith)

def roughExponent (P : Parameters) := 2*P.q*(1+P.q)-(1+2*P.q)*P.v

theorem roughExponent_pos (P : Parameters) (hq : 1 ≤ P.q) : 0 < P.roughExponent := by
  have h : 0 < (1+2*P.q)*(4/3-P.v) := mul_pos (by linarith) (sub_pos.mpr P.hv)
  unfold roughExponent
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (by linarith : 0 ≤ 3*P.q+2)]

namespace grid
variable (hj : P.grid J)
include hj

theorem log_bounds :
    ∃ t : ℝ, ∀ᶠ n in atTop,
      t ≤ log (J n) + P.v * log (P.δ n) ∧
      log (J n) + P.v * log (P.δ n) ≤ log 2 + t := by
  obtain ⟨t,ht,h⟩ := hj
  refine ⟨log t, ?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n he hn
  have hd := P.δ_pos hn
  have hl := log_le_log (by positivity) he.1
  have hu := log_le_log (lt_of_lt_of_le (by positivity) he.1) he.2
  simp (disch := positivity) only [log_mul,log_rpow] at hl hu
  constructor <;> linarith

theorem rough_cover (hq : 1 ≤ P.q) (hw : Rounded L (P.roughWidth J)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      c*P.logPower (2*P.q) P.roughExponent n ≤ eta (L n)^(-P.q)/(P.value J n)^2 ∧
      eta (L n)^(-P.q)/(P.value J n)^2 ≤ C*P.logPower (2*P.q) P.roughExponent n := by
  obtain ⟨t,ht⟩ := hj.log_bounds
  refine ⟨exp ((1+2*P.q)*t),exp ((1+2*P.q)*(log 2+t)+P.q*log 2),
    exp_pos _,exp_pos _,?_⟩
  filter_upwards [ht,hw,hj.pos,P.rough_sample_log hq,log_large.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hb he hJ hn' hl hn
  have hj' : 0 < (J n:ℝ) := by exact_mod_cast (show 0 < J n from hJ)
  have hd := P.δ_pos hn
  have hh := eta_pos (L n)
  have h₁ := log_le_log hh he.1
  have h₂ := log_le_log (hh.trans_le he.1) he.2.le
  unfold roughWidth value at h₁ h₂
  unfold logPower value roughExponent
  have ht' : 0 ≤ 1+2*P.q := by linarith
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_div,log_exp,log_rpow,log_pow,log_sqrt] at h₁ ⊢
    linarith only [mul_le_mul_of_nonneg_left hb.1 ht',mul_le_mul_of_nonneg_left h₁ P.hq.le,
      congrArg ((2+2*P.q)*·) hn']
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_div,log_exp,log_rpow,log_pow,log_sqrt] at h₂ ⊢
    linarith only [mul_le_mul_of_nonneg_left hb.2 ht',mul_le_mul_of_nonneg_left h₂ P.hq.le,
      congrArg ((2+2*P.q)*·) hn']

theorem rough_cover_limit (hq : 1 ≤ P.q) (hw : Rounded L (P.roughWidth J)) :
    Tendsto (fun n => eta (L n)^(-P.q)/(P.value J n)^2) atTop (𝓝 0) := by
  obtain ⟨_,C,_,_,h⟩ := hj.rough_cover hq hw
  refine squeeze_zero' ?_ (h.mono fun _ hn => hn.2)
    (P.logPower_limit (by linarith) (P.roughExponent_pos hq) C)
  filter_upwards with n
  have := eta_pos (L n)
  positivity

theorem smooth_entropy (hq : P.q < 1) (hw : Rounded L (P.smoothWidth J)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      eta (L n)^(-P.q)/(J n:ℝ) ≤ C*P.logPower P.q ((1-P.q/2)*(P.v-P.q)) n := by
  obtain ⟨t,ht⟩ := hj.log_bounds
  refine ⟨exp ((P.q/2-1)*t + P.q*log 2),exp_pos _,?_⟩
  filter_upwards [ht,hw,hj.pos,log_large.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hb he hJ hl hn
  have hj' : 0 < (J n:ℝ) := by exact_mod_cast (show 0 < J n from hJ)
  have hd := P.δ_pos hn
  have hh := eta_pos (L n)
  have h₂ := log_le_log (hh.trans_le he.1) he.2.le
  unfold smoothWidth value at h₂
  unfold logPower
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_div,log_exp,log_rpow,log_pow,log_sqrt] at h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left hb.1 (by linarith : 0 ≤ 1-P.q/2),
    mul_le_mul_of_nonneg_left h₂ P.hq.le,mul_nonneg P.hq.le (P.sample_log hn)]

theorem smooth_entropy_limit (hq : P.q < 1) (hw : Rounded L (P.smoothWidth J)) :
    Tendsto (fun n => eta (L n)^(-P.q)/(J n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hj.smooth_entropy hq hw
  refine squeeze_zero' ?_ h
    (P.logPower_limit P.hq (mul_pos (by linarith) (sub_pos.mpr P.hqv)) C)
  filter_upwards with n
  have := eta_pos (L n)
  positivity

theorem smooth_count_ratio (hw : Rounded L (P.smoothWidth J)) :
    Tendsto (fun n : ℕ => n * eta (L n) / J n) atTop atTop := by
  have hs := ((hj.upper.mul P.log_n).divide (Growth.inv_sample P.R).inv_root).vanish
    (by linarith [P.twice_dim])
  refine tendsto_atTop_mono' atTop ?_ (hj.target_large.atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  filter_upwards [hw,hs.eventually_lt_const zero_lt_one,hj.pos,
    log_large.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n he hs' hJ hl hn
  have hj' : 0 < (J n:ℝ) := by exact_mod_cast (show 0 < J n from hJ)
  have hh := eta_pos (L n)
  rw [div_lt_iff₀ (by positivity),one_mul] at hs'
  have hv := he.2
  rw [smoothWidth,div_lt_iff₀ hl,div_lt_iff₀ (by positivity)] at hv
  rw [le_div_iff₀ hj',div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  have hb := mul_lt_mul_of_pos_right hv hj'
  have hc := mul_le_mul_of_nonneg_left hs'.le
    (by positivity : 0 ≤ 2*eta (L n)*√n)
  nlinarith only [hb,hc,congrArg (fun x => 2*eta (L n)*x)
    (sq_sqrt (Nat.cast_nonneg n))]

theorem smooth_count (hq : P.q < 1) (hw : Rounded L (P.smoothWidth J)) (D : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ n in atTop, D * eta (L n)^(-P.q) + time n ≤ countRate B * (n * eta (L n)) := by
  have ht := (P.time_growth.divide hj.lower).vanish (by linarith [P.vpos])
  have hr := (((hj.smooth_entropy_limit hq hw).const_mul D).add ht).div_atTop
    (hj.smooth_count_ratio hw)
  filter_upwards [hr.eventually_lt_const (countRate_pos hB),hj.pos,
    eventually_gt_atTop (0:ℕ)] with n he hJ hn
  have hj' : 0 < (J n:ℝ) := by exact_mod_cast (show 0 < J n from hJ)
  have hh := eta_pos (L n)
  rw [← mul_div_assoc,← add_div,div_div_div_cancel_right₀ hj'.ne',div_lt_iff₀
    (by positivity)] at he
  exact he.le

theorem smooth_feasible (hq : P.q < 1) (hw : Rounded L (P.smoothWidth J)) (D x : ℝ) :
    ∀ᶠ n in atTop, edgeCoeff D P.q x * eta (L n)^(-P.q) ≤ J n ∧
      (J n : ℝ) * (edgeCoeff D P.q x * eta (L n)^(-P.q)) ≤ n := by
  have hl := (hj.smooth_entropy_limit hq hw).const_mul (edgeCoeff D P.q x)
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const zero_lt_one,hj.pos,hj.dim_small] with n hh hn hd
  rw [← mul_div_assoc,div_lt_iff₀ (by exact_mod_cast (show 0 < J n from hn)),one_mul] at hh
  exact ⟨hh.le,(mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg _)).trans (by rwa [← sq])⟩

theorem smooth_chain (hw : Rounded L (P.smoothWidth J)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (√n)⁻¹ * eta (L n)^(-(3*P.q/2)) / P.value J n ≤
        C * P.logPower (3*P.q/2) (1+3*P.q^2/4-P.v/4*(2+3*P.q)) n := by
  obtain ⟨t,ht⟩ := hj.log_bounds
  refine ⟨exp ((1/2+3*P.q/4)*(log 2+t) + (3*P.q/2)*log 2),exp_pos _,?_⟩
  filter_upwards [ht,hw,hj.pos,log_large.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hb he hJ hl hn
  have hj' : 0 < (J n:ℝ) := by exact_mod_cast (show 0 < J n from hJ)
  have hd := P.δ_pos hn
  have hh := eta_pos (L n)
  have h₂ := log_le_log (hh.trans_le he.1) he.2.le
  unfold smoothWidth value at h₂
  unfold logPower value
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_div,log_exp,log_inv,log_rpow,log_pow,log_sqrt] at h₂ ⊢
  have hp := P.hq
  linarith only [mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ 1/2+3*P.q/4),
    mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_nonneg (by positivity : 0 ≤ 3/2+3*P.q/4) (P.sample_log hn)]

theorem smooth_chain_limit (hw : Rounded L (P.smoothWidth J)) :
    Tendsto (fun n : ℕ => (√n)⁻¹ * eta (L n)^(-(3*P.q/2)) / P.value J n) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hj.smooth_chain hw
  refine squeeze_zero' ?_ h
    (P.logPower_limit (by linarith [P.hq]) (chain_exponent P.hq.le P.hv) C)
  filter_upwards [hj.target_large.eventually_gt_atTop 0] with n hn
  have := eta_pos (L n)
  positivity

end grid
end
end AHT.Power.Parameters
