import AHT.Power.ThresholdBridge

/-!
# Rate bounds for Lemma B.15

The paper uses the width δ²/(√(J/n) log n). The smaller δ² will
only be used to majorize the chain sums in the quantitative bounds.
-/

namespace AHT.Power.Linear

noncomputable section
open Real

structure Scale (q L n J δ : ℝ) : Prop where
  hq : 0 < q
  hq' : q ≤ 4/3
  hL : 1 ≤ L
  hn : 1 ≤ n
  hJ : 1 ≤ J
  hd : 0 < δ
  hd' : δ ≤ 1
  rate : n⁻¹ ≤ δ^(2+q)
  dim : J ≤ L * δ^(-(4/3:ℝ))

def level (n : ℝ) := 1 + 2 * log n

def gain (q : ℝ) := q / (4 * (2+q))

def penalty (q : ℝ) := (1 + 2/gain q)^2

variable {q L n J δ A D m : ℝ} (s : Scale q L n J δ)
include s

theorem level_ge : 1 ≤ level n :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (log_nonneg s.hn))

theorem inv_small : n⁻¹ ≤ δ :=
  s.rate.trans (by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_ge s.hd s.hd' (show 1 ≤ 2+q by linarith [s.hq]))

theorem dim_sample : J ≤ L*n := by
  have : 0 < n := zero_lt_one.trans_le s.hn
  refine s.dim.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans s.hL))
  rw [rpow_neg s.hd.le,inv_le_comm₀ (by have := s.hd; positivity) this]
  exact s.rate.trans (rpow_le_rpow_of_exponent_ge s.hd s.hd' (by linarith [s.hq]))

theorem dimension : √J ≤ √L * δ^(-(2/3:ℝ)) := by
  refine (sqrt_le_sqrt s.dim).trans_eq ?_
  rw [sqrt_mul (zero_le_one.trans s.hL),sqrt_eq_rpow (δ ^ _),← rpow_mul s.hd.le]
  norm_num

theorem inv_root : 1/√n ≤ δ^(1+q/2) := by
  have h := sqrt_le_sqrt s.rate
  rw [sqrt_inv, sqrt_eq_rpow (δ ^ _),← rpow_mul s.hd.le,
    show (2+q)*(1/2) = 1+q/2 by ring] at h
  exact (one_div _).le.trans h

theorem root_dimension : √J / √n ≤ √L := by
  have hn := zero_lt_one.trans_le s.hn
  rw [div_le_iff₀ (by positivity),← sqrt_mul (zero_le_one.trans s.hL)]
  exact sqrt_le_sqrt (dim_sample s)

theorem level_cost : (level n)^2 / √n ≤ penalty q * δ := by
  have hn := zero_lt_one.trans_le s.hn
  have hq := s.hq
  have hq₀ := s.hq'
  have hd := s.hd
  have hg : 0 < gain q := by unfold gain; positivity
  have he : 0 < 1/2-2*gain q := by
    unfold gain
    field_simp
    linarith
  have hu : level n ≤ (1+2/gain q) * n^(gain q) := by
    unfold level
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact add_le_add (one_le_rpow s.hn hg.le)
      (mul_le_mul_of_nonneg_left (log_le_rpow_div hn.le hg) (by norm_num))
  have hlev := level_ge s
  calc
    _ ≤ ((1+2/gain q) * n^(gain q))^2 / √n :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hu _) (sqrt_nonneg _)
    _ = penalty q * (n⁻¹)^(1/2-2*gain q) := by
      rw [mul_pow,sqrt_eq_rpow,inv_rpow hn.le,
        ← rpow_neg hn.le,← rpow_two (n^gain q),← rpow_mul hn.le]
      unfold penalty
      rw [mul_div_assoc,← rpow_sub hn]
      congr 2
      ring
    _ ≤ penalty q * (δ^(2+q))^(1/2-2*gain q) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) s.rate he.le) (sq_nonneg _)
    _ = _ := by
      rw [← rpow_mul hd.le,show (2+q)*(1/2-2*gain q) = 1 by
        unfold gain
        field_simp
        ring,rpow_one]

theorem coefficient : √J/n ≤ √L * δ^(4/3+q) := by
  have hn := zero_lt_one.trans_le s.hn
  have hd := s.hd
  rw [div_eq_mul_inv]
  refine (mul_le_mul (dimension s) s.rate (by positivity) (by have := s.hL; positivity)).trans_eq ?_
  rw [mul_assoc,← rpow_add hd,show -(2/3:ℝ)+(2+q) = 4/3+q by ring]

end
end AHT.Power.Linear
