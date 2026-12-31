import AHT.Power.LinearBudget

/-!
# Summing the two entropy terms down to δ²

For positive exponent p use the radius mδ in the first term of the
geometric series. When p is zero use the logarithmic sum explicitly.
When p is negative use the terminal width. Each term is bounded by a
constant times mδ² before division by the squared minimum radius.
-/

namespace AHT.Power.Linear

noncomputable section
open Real

variable {q L n J δ A a m p : ℝ}

def decreasing (p : ℝ) := 1/(1-(2:ℝ)^(-p))

def harmonic : ℝ := 6 * 2^((1:ℝ)/6) / log 2 + 1

def increasing (p : ℝ) := (2:ℝ)^(-p) * ((1:ℝ)/2)^p / ((2:ℝ)^(-p)-1)

def second (p : ℝ) :=
  if 0 < p then decreasing p else if p = 0 then harmonic else increasing p

theorem positive (hd : 0 < δ) (hd' : δ ≤ 1)
    (hm : 1 ≤ m) (hp : 0 < p) (hp' : p ≤ 1) (ha : 2 ≤ a+p) :
    δ^a * envelope (m*δ) (δ^2) p ≤ decreasing p * m * δ^2 := by
  have hm' := zero_lt_one.trans_le hm
  have hv : 0 < 1-(2:ℝ)^(-p) := sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith))
  have h₁ : (m*δ/8)^p ≤ m * δ^p := by
    refine (rpow_le_rpow (by positivity) (by linarith [show 0 ≤ m*δ by positivity] :
      m*δ/8 ≤ m*δ) hp.le).trans ?_
    rw [mul_rpow hm'.le hd.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hm hp'
  have h₂ : δ^(a+p) ≤ δ^2 := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge hd hd' ha
  simp only [envelope,sumRate,hp.ne',hp,ite_false,ite_true,decreasing]
  calc
    _ ≤ δ^a * (m*δ^p / (1-(2:ℝ)^(-p))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ hv.le) (by positivity)
    _ = 1/(1-(2:ℝ)^(-p))*m*δ^(a+p) := by rw [rpow_add hd]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem critical (hd : 0 < δ) (hd' : δ ≤ 1) (hm : 1 ≤ m) :
    δ^((7:ℝ)/3) * envelope (m*δ) (δ^2) 0 ≤ harmonic * m * δ^2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hpow : (2/δ^2)^((1:ℝ)/6) = 2^((1:ℝ)/6) * δ^(-(1/3:ℝ)) := by
    rw [div_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← rpow_two δ,← rpow_mul hd.le,
      rpow_neg hd.le,div_eq_mul_inv]
    norm_num
  have hlog : log (2/δ^2) ≤ 6 * (2^((1:ℝ)/6) * δ^(-(1/3:ℝ))) := by
    rw [← hpow]
    linarith only [log_le_rpow_div (by positivity : 0 ≤ 2/δ^2) (by norm_num : (0:ℝ)<1/6)]
  have hscale : δ^((7:ℝ)/3) ≤ δ^2 := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge hd hd' (by norm_num)
  have he : δ^((7:ℝ)/3) * δ^(-(1/3:ℝ)) = δ^2 := by rw [← rpow_add hd]; norm_num
  simp only [envelope,sumRate,lt_self_iff_false,ite_false,ite_true,harmonic]
  calc
    _ ≤ δ^((7:ℝ)/3) * (6*(2^((1:ℝ)/6)*δ^(-(1/3:ℝ))) / log 2 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hlog hl.le) _)
        (by positivity)
    _ = 6*2^((1:ℝ)/6)/log 2 * δ^2 + δ^((7:ℝ)/3) := by rw [← he]; ring
    _ ≤ (6*2^((1:ℝ)/6)/log 2 + 1)*δ^2 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm)
      (sq_nonneg _)

theorem negative (hd : 0 < δ) (hd' : δ ≤ 1)
    (hm : 1 ≤ m) (hp : p < 0) (ha : 2 ≤ a+2*p) :
    δ^a * envelope (m*δ) (δ^2) p ≤ increasing p * m * δ^2 := by
  have hv : 0 < (2:ℝ)^(-p)-1 := sub_pos.mpr
    (one_lt_rpow (by norm_num : (1:ℝ)<2) (by linarith))
  have hpow : (δ^2 / 2)^p = δ^(2*p) * ((1:ℝ)/2)^p := by
    rw [show δ^2/2 = δ^2*((1:ℝ)/2) by ring,mul_rpow (by positivity) (by norm_num),
      ← rpow_two δ,← rpow_mul hd.le]
  have hi : 0 ≤ increasing p := by unfold increasing; positivity
  have hscale : δ^(a+2*p) ≤ δ^2 := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge hd hd' ha
  simp only [envelope,sumRate,not_lt.mpr hp.le,hp.ne,ite_false,hpow]
  calc
    _ = increasing p * δ^(a+2*p) := by unfold increasing; rw [rpow_add hd]; ring
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right hi hm) hscale (by positivity)
      (mul_nonneg hi (zero_le_one.trans hm))

theorem second_term (hd : 0 < δ) (hd' : δ ≤ 1) (hm : 1 ≤ m)
    (hq : 0 < q) (hq' : q ≤ 4/3) :
    δ^(4/3+q) * envelope (m*δ) (δ^2) (1-q) ≤ second (1-q) * m * δ^2 := by
  unfold second
  split
  · exact positive hd hd' hm (by assumption) (by linarith) (by linarith)
  split
  next h =>
    rw [show 4/3+q = 7/3 by linarith,h]
    exact critical hd hd' hm
  · exact negative hd hd' hm (lt_of_le_of_ne (not_lt.mp (by assumption)) (by assumption)) (by linarith)

end
end AHT.Power.Linear
