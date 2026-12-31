import AHT.Power.CanonicalScale

/-!
# The selected grid, divergent normalization, and a dyadic terminal width
-/

namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology

variable {P : Parameters} {J : ℕ → ℕ}

namespace grid
variable (h : P.grid J)
include h

theorem pos : ∀ᶠ n in atTop, 1 ≤ J n := by
  obtain ⟨t,ht,htJ⟩ := h
  filter_upwards [htJ,eventually_ge_atTop (1:ℕ)] with n hh hn
  have hj : 0 < (J n : ℝ) := (mul_pos ht (rpow_pos_of_pos (P.δ_pos hn) _)).trans_le hh.1
  exact_mod_cast hj

theorem upper : Growth P.R P.v (fun n => J n) := by
  obtain ⟨t,ht,htJ⟩ := h
  refine (((P.δ_inverse.rpow P.vpos).scale (2*t)).weaken (one_mul _).le).mono ?_
  filter_upwards [htJ,eventually_ge_atTop (1:ℕ)] with n hh hn
  rw [abs_of_nonneg (Nat.cast_nonneg _),inv_rpow (P.δ_pos hn).le,← rpow_neg (P.δ_pos hn).le]
  exact hh.2.trans (le_abs_self _)

theorem lower : Growth P.R (-P.v) (fun n => (J n : ℝ)⁻¹) := by
  obtain ⟨t,ht,htJ⟩ := h
  refine (((P.δ_upper.rpow P.vpos).scale t⁻¹).weaken (by linarith : -1*P.v ≤ -P.v)).mono ?_
  filter_upwards [htJ,eventually_ge_atTop (1:ℕ)] with n hh hn
  have hd := P.δ_pos hn
  have hlo := hh.1
  rw [rpow_neg hd.le] at hlo
  have hj := (by positivity : 0 < t * (P.δ n ^ P.v)⁻¹).trans_le hlo
  rw [abs_of_pos (inv_pos.mpr hj),abs_of_pos (by positivity : 0 < t⁻¹ * P.δ n ^ P.v)]
  have hh' := (one_div_le_one_div_of_le (by positivity) hlo)
  simpa only [one_div,mul_inv,inv_inv] using hh'

theorem target_inverse : Growth P.R (P.v/2-P.d) (fun n => (P.value J n)⁻¹) := by
  have hh := h.upper.root.mul ((Growth.inv_sample P.R).mul P.δ_inverse.sq)
  refine (hh.weaken (by unfold R; dsimp; linarith :
    P.v/2 + (-P.R.b+(1+1)) ≤ P.v/2-P.d)).eq ?_
  filter_upwards with n
  rw [value,inv_div,div_eq_mul_inv,mul_inv,inv_pow]

theorem target_large : Tendsto (P.value J) atTop atTop := by
  have hpos := h.pos
  obtain ⟨t,ht,htJ⟩ := h
  refine tendsto_atTop_mono' atTop ?_ (loglog.atTop_div_const (by positivity : 0 < √(2*t)))
  filter_upwards [htJ,hpos,eventually_ge_atTop (1:ℕ)] with n hh hj hn
  have hd := P.δ_pos hn
  have hv := P.vpos
  have hb : 0 < 2 + P.v/2 := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hj' : 0 < (J n : ℝ) := by exact_mod_cast (show 0 < J n from hj)
  have hr : (√(log (log n)) / n) ^ (1/(2+P.v/2)) ≤ P.δ n := by
    rw [P.rate_eq n]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hp := rpow_le_rpow (by positivity) hr hb.le
  rw [← rpow_mul (by positivity),one_div_mul_cancel hb.ne',rpow_one,
    rpow_add hd,rpow_two,div_le_iff₀ hn'] at hp
  have hd' := sqrt_le_sqrt hh.2
  rw [sqrt_mul (by positivity : (0:ℝ)≤2*t),rpow_neg hd.le,sqrt_inv,sqrt_eq_rpow (P.δ n ^ _),
    ← rpow_mul hd.le, show P.v*(1/2) = P.v/2 by ring] at hd'
  unfold value
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul hp hd' (by positivity) (by positivity)).trans_eq ?_
  field_simp

end grid

structure Terminal (P : Parameters) (a : ℝ) (L : ℕ → ℕ) : Prop where
  upper : Growth P.R (-a) (fun n => eta (L n))
  lower : Growth P.R a (fun n => (eta (L n))⁻¹)

theorem terminal (P : Parameters) {a : ℝ} (ha : 0 < a) : ∃ L, Terminal P a L := by
  have ht (n : ℕ) : ∃ i, eta i ≤ (max 1 (P.R.size n))^(-a) ∧
      (max 1 (P.R.size n))^(-a) < 2*eta i :=
    dyadic_scale (rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
      (rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (neg_nonpos.mpr ha.le))
  choose L hL using ht
  refine ⟨L,(Growth.base P.R (-a)).mono ?_,((Growth.base P.R a).scale 2).mono ?_⟩
  · filter_upwards [P.R.one] with n hn
    have hh := (hL n).1
    rw [max_eq_right hn] at hh
    rw [abs_of_pos (eta_pos _)]
    exact hh.trans (le_abs_self _)
  · filter_upwards [P.R.one] with n hn
    have hh := (hL n).2
    have hp := zero_lt_one.trans_le hn
    have he := eta_pos (L n)
    rw [max_eq_right hn,rpow_neg hp.le,inv_lt_iff_one_lt_mul₀ (by positivity)] at hh
    rw [abs_of_pos (inv_pos.mpr he),abs_of_pos (by positivity : 0 < 2*P.R.size n^a),
      inv_le_iff_one_le_mul₀ he]
    linarith

theorem Terminal.entropy {a : ℝ} {L : ℕ → ℕ} (h : Terminal P a L) :
    Growth P.R (a*P.q) (fun n => eta (L n)^(-P.q)) := by
  refine (h.lower.rpow P.hq).eq ?_
  filter_upwards with n
  rw [rpow_neg (eta_pos _).le,inv_rpow (eta_pos _).le]

end
end AHT.Power.Parameters
