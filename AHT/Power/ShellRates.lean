import AHT.Power.LinearWindow

/-! Relative bounds for the dyadic shells in Lemma B.15. -/
noncomputable section
namespace AHT.Power.Linear
open Real Filter
open scoped Topology

variable {q v L Λ n J δ m A D p : ℝ}

def decay (a : ℝ) (k : ℕ) (n : ℝ) := (n^(-(1/8:ℝ)))^a * (log n)^k

theorem decay_zero {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n : ℕ => decay a k n) atTop (𝓝 0) := by
  have he : 0 < a/16 := by positivity
  refine squeeze_zero' ?_ ?_
    ((tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [RES.log_top.eventually_ge_atTop 0] with n hl
    unfold decay
    positivity
  filter_upwards [RES.log_power_small 1 k he,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [one_mul,rpow_natCast] at h
  have hp : 0 < (n:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n:ℝ)^(-(1/8:ℝ)))^a)).trans_eq ?_
  rw [← rpow_mul hp.le,← rpow_add hp,show -(1/8:ℝ)*a + a/16 = -(a/16) by ring]
  rfl

theorem decay_bound (W : Window q Λ n J δ) (hd : 0 < δ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    δ^a * (log n)^k ≤ decay a k n :=
  mul_le_mul_of_nonneg_right (rpow_le_rpow hd.le W.polynomial ha.le)
    (pow_nonneg (zero_le_one.trans W.logs) k)

theorem selected_root (hd : 0 < δ) (hj : J ≤ 2*δ^(-v)) :
    √J ≤ √2 * δ^(-v/2) := by
  refine (sqrt_le_sqrt hj).trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_eq_rpow (δ^_),← rpow_mul hd.le,
    show -v * (1/2) = -v/2 by ring]

theorem root_decay (W : Window q Λ n J δ) (hd : 0 < δ) (hj : J ≤ 2*δ^(-v))
    (hv : v < 4/3) (k : ℕ) : √J*δ*(log n)^k ≤ √2 * decay (1-v/2) k n := by
  have hl := zero_lt_one.trans_le W.logs
  have h := mul_le_mul_of_nonneg_right (selected_root hd hj)
    (by positivity : 0 ≤ δ*(log n)^k)
  rw [← mul_assoc,← mul_assoc, mul_assoc (√2) _ δ,← rpow_add_one hd.ne',
    show -v/2+1 = 1-v/2 by ring,mul_assoc (√2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (decay_bound W hd (by linarith : 0 < 1-v/2) k) (sqrt_nonneg _))

def directionError (q v n : ℝ) :=
  5 * decay (q/2) 1 n + (√2 * decay (1-v/2) 0 n)^(1/(1+q)) +
    6 * (√2 * decay (1-v/2) 0 n) * (decay (q/2) 1 n)^2

theorem direction_zero (hq : 0 < q) (hv : v < 4/3) :
    Tendsto (fun n : ℕ => directionError q v n) atTop (𝓝 0) := by
  have hX := (decay_zero (by linarith : 0 < 1-v/2) 0).const_mul (√2)
  have hY := decay_zero (half_pos hq) 1
  have hp : 0 < 1/(1+q) := by positivity
  simpa only [directionError,mul_zero,zero_mul,zero_add,add_zero,zero_rpow hp.ne']
    using ((hY.const_mul 5).add (hX.rpow_const (Or.inr hp.le))).add
      ((hX.const_mul 6).mul (hY.pow 2))

theorem first_term (s : Scale q L n J δ) (hm : 1 ≤ m) (hA : 0 < A)
    (ε : ℝ) :
    8*(A/√n)*√D*envelope (m*δ) ε (1-q/2) ≤
      8*A*√D*decreasing (1-q/2)*m^(-(1+q/2))*(m*δ)^2 := by
  have hd := s.hd
  have hp : 0 < 1-q/2 := by linarith [s.hq']
  have hm' := zero_lt_one.trans_le hm
  have hv : 0 < 1-(2:ℝ)^(-(1-q/2)) := sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith))
  have hh := rpow_le_rpow (by positivity : 0 ≤ m*δ/8)
    (by linarith [show 0 ≤ m*δ by positivity] : m*δ/8 ≤ m*δ) hp.le
  have hb := mul_le_mul (inv_root s) (div_le_div_of_nonneg_right hh hv.le)
    (by positivity) (by positivity)
  have he : δ^(1+q/2)*(m*δ)^(1-q/2) = m^(-(1+q/2))*(m*δ)^2 := by
    rw [mul_rpow hm'.le hd.le,mul_left_comm,← rpow_add hd,
      show 1+q/2+(1-q/2) = 2 by ring,mul_pow,← mul_assoc,← rpow_two m,← rpow_add hm',
      show -(1+q/2)+2 = 1-q/2 by ring,rpow_two]
  rw [← mul_div_assoc (δ^_), he] at hb
  simp only [envelope,sumRate,hp.ne',hp,ite_false,ite_true,decreasing]
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*A*√D by positivity)
  simp only [div_eq_mul_inv,one_mul] at h ⊢
  linarith only [h]

theorem direction_term (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (hj : J ≤ 2*δ^(-v)) (hv : v < 4/3) (hA : 0 < A) :
    tailBound (A*directionRate q n J) (A/√n) (A*√J*log n/n) (4*log n) +
      2*(A/√n + A*√J*log n/n) ≤ A * directionError q v n * δ := by
  have hn := zero_lt_one.trans_le s.hn
  have hq := s.hq
  have hd := s.hd
  have hl := W.logs
  have hl' := zero_lt_one.trans_le hl
  have hX := root_decay W hd hj hv 0
  rw [pow_zero,mul_one] at hX
  obtain ⟨h₁,h₂,h₃⟩ := shell_reduction s.hn (zero_lt_one.trans_le s.hJ) hd hq s.rate
  have hY := decay_bound W hd (half_pos hq) 1
  rw [pow_one] at hY
  replace h₂ := h₂.trans hY
  have h₁' := (div_le_iff₀ hd).mp (h₁.trans (rpow_le_rpow (by positivity)
    hX (by positivity : 0 ≤ 1/(1+q))))
  rw [← div_div] at h₃
  have h₃' := (div_le_iff₀ hd).mp (h₃.le.trans (mul_le_mul hX
    (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _)
      ((by positivity : 0 ≤ √J*δ).trans hX)))
  rw [← div_div,div_le_iff₀ hd] at h₂
  have hroot : √(4*log n) + 2 ≤ 4*log n := by
    have := sqrt_le_iff.mpr (show 0 ≤ 2*log n ∧ 4*log n ≤ (2*log n)^2 from
      ⟨by positivity,by nlinarith⟩)
    linarith
  have h₄ := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 1/√n)
  have h₅ := mul_le_mul_of_nonneg_left (by linarith : 4*log n + 2 ≤ 6*log n)
    (by positivity : 0 ≤ √J*log n/n)
  rw [mul_assoc A (directionError q v n)]
  refine le_trans (b := A*(5*(log n/√n) + (√J/n)^(1/(1+q)) + 6*(√J*(log n)^2/n))) ?_
    (mul_le_mul_of_nonneg_left ?_ hA.le)
  · unfold tailBound directionRate
    have h₆ := mul_le_mul_of_nonneg_left h₄ hA.le
    have h₇ := mul_le_mul_of_nonneg_left h₅ hA.le
    simp only [div_eq_mul_inv] at h₆ h₇ ⊢
    linarith only [h₆,h₇]
  · unfold directionError
    linarith only [h₁',h₂,h₃']

def logCost (q : ℝ) :=
  if q = 1 then 2 + 2 / log 2 else increasing (1-q)

theorem logCost_nonneg (h : 1 ≤ q) : 0 ≤ logCost q := by
  unfold logCost
  split
  · have : 0 < log 2 := log_pos (by norm_num)
    positivity
  next hne =>
    have hv : 0 < (2:ℝ)^(-(1-q))-1 := sub_pos.mpr
      (one_lt_rpow (by norm_num : (1:ℝ)<2) (by grind))
    unfold increasing
    positivity

theorem large_entropy (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (h : 1 ≤ q) (m : ℝ) :
    envelope (m*δ) (width n J δ) (1-q) ≤ logCost q * δ^(2*(1-q)) * log n := by
  have hd := s.hd
  have hl := W.logs
  have hl' : 0 < log 2 := log_pos (by norm_num)
  rcases h.eq_or_lt with hq|hq
  · subst q
    have hp := (sq_pos_of_pos hd).trans_le (width_bounds s W).1
    have hlog := width_log s W
    simp only [sub_self,envelope,sumRate,lt_self_iff_false,ite_false,ite_true,logCost,
      mul_zero,rpow_zero,mul_one]
    rw [show (2:ℝ)/width n J δ = 2*(1/width n J δ) by ring,
      log_mul (by norm_num) (by positivity),add_div,div_self hl'.ne']
    have hh := div_le_div_of_nonneg_right hlog hl'.le
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,hl]
  have hp : 1-q < 0 := by linarith
  have hpow : (δ^2 / 2)^(1-q) = δ^(2*(1-q)) * ((1:ℝ)/2)^(1-q) := by
    rw [show δ^2/2 = δ^2*((1:ℝ)/2) by ring,mul_rpow (by positivity) (by norm_num),
      ← rpow_two δ,← rpow_mul hd.le]
  refine (envelope_mono (sq_pos_of_pos hd) (width_bounds s W).1 _).trans ?_
  have := logCost_nonneg hq.le
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hl)
  simp only [envelope,sumRate,not_lt.mpr hp.le,hp.ne,ite_false,hpow,
    logCost,hq.ne',increasing]
  exact le_of_eq (by ring)

def entropyError (q v n : ℝ) :=
  if q < 1 then decreasing (1-q) * √2 * decay (1-v/2) 1 n
  else logCost q * √2 * decay (2-q-v/2) 2 n

theorem entropy_zero (h : q < v) (hv : v < 4/3) :
    Tendsto (fun n : ℕ => entropyError q v n) atTop (𝓝 0) := by
  by_cases hp : q < 1
  · simpa only [entropyError,hp,ite_true,mul_zero] using
      (decay_zero (by linarith : 0 < 1-v/2) 1).const_mul (decreasing (1-q) * √2)
  have hgap : 0 < 2-3*v/2 := by linarith
  have he : 2-3*v/2 < 2-q-v/2 := by linarith
  simpa only [entropyError,hp,ite_false,mul_zero] using
    (decay_zero (hgap.trans he) 2).const_mul (logCost q * √2)

theorem critical_shell (s : Scale q L n J δ) (hj : J ≤ 2*δ^(-v)) :
    √J*(log n)^2/(n*δ^(2*q)) ≤ √2 * δ^(2-q-v/2)*(log n)^2 := by
  have hd := s.hd
  have hn := zero_lt_one.trans_le s.hn
  have hh := mul_le_mul (selected_root hd hj) s.rate (by positivity) (by positivity)
  rw [mul_assoc,← rpow_add hd] at hh
  rw [← div_div,div_le_iff₀ (by positivity)]
  have hpow : δ^(2-q-v/2)*δ^(2*q) = δ^(-v/2+(2+q)) := by
    rw [← rpow_add hd]
    congr 1
    ring
  rw [mul_right_comm,mul_assoc (√2) _ (δ^_),hpow]
  rw [div_eq_mul_inv _ n]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (log n))]

theorem entropy_term (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (hj : J ≤ 2*δ^(-v)) (h : q < v) (hv : v < 4/3) (hm : 1 ≤ m) :
    √J*log n/n*envelope (m*δ) (width n J δ) (1-q) ≤ entropyError q v n*(m*δ)^2 := by
  have hd := s.hd
  have hn := zero_lt_one.trans_le s.hn
  have hl := zero_lt_one.trans_le W.logs
  have hm' := zero_lt_one.trans_le hm
  unfold entropyError
  split
  next hp =>
    have hpos : 0 < 1-q := by linarith
    have hde : 0 < decreasing (1-q) :=
      one_div_pos.mpr (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
    have henv := positive (a := 1+q) hd s.hd' hm hpos (by linarith [s.hq]) (by linarith)
    have hroot := root_decay W hd hj hv 1
    rw [pow_one] at hroot
    have hδ := mul_le_mul_of_nonneg_right s.rate (envelope_nonneg hd s.hd' hm (1-q))
    rw [show 2+q=1+(1+q) by ring,rpow_add hd 1 (1+q),rpow_one,mul_assoc δ] at hδ
    replace hδ := hδ.trans (mul_le_mul_of_nonneg_left henv hd.le)
    have hprod := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ √J*log n)
    have hscale := mul_le_mul hroot
      (show m*δ^2 ≤ (m*δ)^2 by rw [mul_pow]; gcongr; nlinarith)
      (by positivity) ((by positivity : 0 ≤ √J*δ*log n).trans hroot)
    refine (mul_le_mul_of_nonneg_left
      (envelope_mono (sq_pos_of_pos hd) (width_bounds s W).1 _) (by positivity)).trans ?_
    rw [div_eq_mul_inv _ n]
    linarith only [hprod,mul_le_mul_of_nonneg_left hscale hde.le]
  next hp =>
    have hq := le_of_not_gt hp
    have hc := logCost_nonneg hq
    have he := decay_bound W hd (by linarith : 0 < 2-q-v/2) 2
    have hG : √J*(log n)^2/(n*δ^(2*q)) ≤ √2 * decay (2-q-v/2) 2 n := (critical_shell s hj).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (sqrt_nonneg _))
    have hpow : δ^(2*(1-q)) = δ^2 / δ^(2*q) := by
      rw [← rpow_two,← rpow_sub hd]
      congr 1
      ring
    have henv := mul_le_mul_of_nonneg_left (large_entropy s W hq m)
      (by positivity : 0 ≤ √J*log n/n)
    rw [hpow] at henv
    have hscale := mul_le_mul hG
      (pow_le_pow_left₀ hd.le (le_mul_of_one_le_left hd.le hm) 2) (sq_nonneg _)
      ((by positivity : 0 ≤ √J*(log n)^2/(n*δ^(2*q))).trans hG)
    have hfinal := mul_le_mul_of_nonneg_left hscale hc
    simp only [div_eq_mul_inv,mul_inv_rev] at henv hfinal ⊢
    linarith only [henv,hfinal]

def leading (q A D m : ℝ) := 8*A*√D*decreasing (1-q/2)*m^(-(1+q/2))

def remainder (q v Λ A D m n : ℝ) :=
  8*directionFactor A Λ*D*entropyError q v n +
    (4*directionFactor A Λ/m)*directionError q v n + charge A Λ / m^2 / log n

theorem leading_zero (hq : 0 < q) (A D : ℝ) :
    Tendsto (leading q A D) atTop (𝓝 0) := by
  simpa only [leading,mul_zero] using
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1+q/2)).const_mul
      (8*A*√D*decreasing (1-q/2))

theorem remainder_zero (hq : 0 < q) (h : q < v) (hv : v < 4/3) (Λ A D m : ℝ) :
    Tendsto (fun n : ℕ => remainder q v Λ A D m n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => charge A Λ / m^2 / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop RES.log_top
  simpa only [remainder,mul_zero,zero_add,add_zero] using
    (((entropy_zero h hv).const_mul (8*directionFactor A Λ*D)).add
      ((direction_zero hq hv).const_mul (4*directionFactor A Λ/m))).add hlog

theorem shell_relative (s : Scale q L n J δ) (W : Window q Λ n J δ)
    (hj : J ≤ 2*δ^(-v)) (h : q < v) (hv : v < 4/3)
    (hm : 1 ≤ m) (hA : 0 < A) (hD : 0 ≤ D) :
    relativeNumerator (directionFactor A Λ * directionRate q n J)
      (directionFactor A Λ / √n) (directionFactor A Λ * √J * log n / n)
      D q (m*δ) (4*log n) (width n J δ) (charge A Λ * √(J/n)) ≤
      (leading q (directionFactor A Λ) D m + remainder q v Λ A D m n)*(m*δ)^2 := by
  have hm' := zero_lt_one.trans_le hm
  have hd := s.hd
  have hl := zero_lt_one.trans_le W.logs
  have hf : 0 < directionFactor A Λ := by unfold directionFactor; positivity
  have h₁ := first_term (D := D) s hm hf (width n J δ)
  have h₂ := mul_le_mul_of_nonneg_left (entropy_term s W hj h hv hm)
    (by positivity : 0 ≤ 8*directionFactor A Λ*D)
  have h₃ := mul_le_mul_of_nonneg_right (direction_term s W hj hv hf)
    (by positivity : 0 ≤ 4*(m*δ))
  have h₄ : width n J δ * (charge A Λ * √(J/n)) = charge A Λ / m^2 / log n * (m*δ)^2 := by
    rw [mul_left_comm,(width_bounds s W).2.2]
    field_simp
  have heq : 4*directionFactor A Λ/m*directionError q v n*(m*δ)^2 =
      directionFactor A Λ * directionError q v n * δ * (4*(m*δ)) := by field_simp
  unfold relativeNumerator leading remainder
  rw [h₄,add_mul,add_mul,add_mul,heq]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

/-- Choose the separation constant first, then the sample size uniformly in the pair. -/
theorem paper_criterion (hq : 0 < q) (h : q < v) (hv : v < 4/3)
    (hA : 0 < A) (hD : 0 ≤ D) (L Λ : ℝ) :
    ∀ᶠ m in atTop, ∀ᶠ n : ℕ in atTop, ∀ J δ : ℝ, Scale q L n J δ → Window q Λ n J δ →
      J ≤ 2*δ^(-v) →
      relativeNumerator (directionFactor A Λ * directionRate q n J)
        (directionFactor A Λ / √n) (directionFactor A Λ * √J * log n / n)
        D q (m*δ) (4*log n) (width n J δ) (charge A Λ * √(J/n)) ≤ (m*δ)^2/16 := by
  have hz := (leading_zero hq (directionFactor A Λ) D).const_mul 4
  rw [mul_zero] at hz
  filter_upwards [eventually_ge_atTop (1:ℝ),hz.eventually_lt_const
    (show (0:ℝ) < 1/8 by norm_num)] with m hm hlead
  have hr := (remainder_zero hq h hv Λ A D m).const_mul 4
  rw [mul_zero] at hr
  filter_upwards [hr.eventually_le_const (show (0:ℝ) < 1/8 by norm_num)] with n hrem J δ s W hj
  refine (shell_relative s W hj h hv hm hA hD).trans ?_
  have hh : leading q (directionFactor A Λ) D m + remainder q v Λ A D m n ≤ 1/16 := by
    linarith only [hlead,hrem]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hh) (sq_nonneg _)

end AHT.Power.Linear
