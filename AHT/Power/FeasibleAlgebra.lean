import AHT.Power.Transfer

/-!
# Deterministic comparisons in Steps 1.1, 2 and 3 of Lemma B.14
-/

namespace AHT.Power
noncomputable section
open Real

variable {n j δ τ m x A G a c E d : ℝ}

theorem finite_signal (hn : 0 < n) (hj : 0 < j) (hd : 0 < δ)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hm : 0 ≤ m)
    (h₁ : 12*A*δ ≤ m) (h₂ : 4*G*δ ≤ m)
    (he : m ≤ x + A*(δ + √(j/n))) (hgrid : j/n ≤ 2*δ^2)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) :
    1/8 * (n*m^2/√j) ≤ ((n*x)^2-n*(G*√j)^2) / (n*(τ*(1-τ)*√j)) := by
  have hroot : √(j/n) ≤ 2*δ := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hx : 3/4*m ≤ x := by linarith [mul_le_mul_of_nonneg_left hroot hA]
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 3/4*m by positivity) hx 2
  have h₄ := pow_le_pow_left₀ (show 0 ≤ 4*G*δ by positivity) h₂ 2
  have h₅ := (div_le_iff₀ hn).mp hgrid
  have hl : (G*√j)^2 ≤ n*m^2/8 := by
    rw [mul_pow,sq_sqrt hj.le]
    linarith only [mul_le_mul_of_nonneg_left h₄ hn.le,
      mul_le_mul_of_nonneg_left h₅ (sq_nonneg G)]
  have hm' : n*m^2/8 ≤ n*x^2 - (G*√j)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hn.le,hl,
      mul_nonneg hn.le (sq_nonneg m)]
  have hp := mul_pos hτ.1 (sub_pos.mpr hτ.2)
  have ht : τ*(1-τ) ≤ 1 := by nlinarith [sq_nonneg (τ-1/2)]
  calc
    _ = (n*(n*m^2/8)) / (n*√j) := by field_simp
    _ ≤ (n*(n*m^2/8)) / (n*(τ*(1-τ)*√j)) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ht) hn.le)
    _ ≤ _ := div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hm' hn.le]) (by positivity)

theorem mean_control (hc : 0 < c) (hA : 0 ≤ A) (ha : 0 ≤ a) (hm : δ ≤ m)
    (he : E ≤ x + A*(δ+√(j/n))) (hp : c*x ≤ m + a*δ) :
    E ≤ ((1+a)/c+A)*m + A*√(j/n) := by
  have hh : x ≤ (1+a)/c*m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left hm ha]
  linarith [mul_le_mul_of_nonneg_left hm hA]

def tolerance (a A G τ : ℝ) := (τ*(1-τ)/16)/(2*a^2 + 2*A^2 + G^2 + 1)

theorem tolerance_pos (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (a A G : ℝ) :
    0 < tolerance a A G τ := by
  have ht := mul_pos hτ.1 (sub_pos.mpr hτ.2)
  unfold tolerance
  positivity

theorem transfer_small (hn : 0 < n) (hj : 1 ≤ j) (hd : 0 < δ)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hm : δ ≤ m) (hE : 0 ≤ E)
    (he : E ≤ a*m+A*√(j/n)) (hd₀ : 0 ≤ d)
    (h₁ : d*√j ≤ tolerance a A G τ) (h₂ : 1 ≤ n*δ^2/√j) :
    d * ((n*E)^2 + n*(G*√j)^2) / (n*(τ*(1-τ)*√j)) ≤ 1/16 * (n*m^2/√j) := by
  let e := tolerance a A G τ
  have hpos := tolerance_pos hτ a A G
  have hj' := zero_lt_one.trans_le hj
  have hs := sqrt_pos_of_pos hj'
  have hl : 1 ≤ √j := by simpa using sqrt_le_sqrt hj
  have hd' : d ≤ e := (le_mul_of_one_le_right hd₀ hl).trans h₁
  have hq : √j ≤ n*m^2 := by
    rw [one_le_div hs] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hm _) hn.le)
  have hJ : d*j ≤ e*(n*m^2) := by
    have hh := mul_le_mul h₁ hq hs.le hpos.le
    rwa [mul_assoc d,mul_self_sqrt hj'.le] at hh
  have hsq : E^2 ≤ 2*a^2*m^2+2*A^2*(j/n) := by
    refine (pow_le_pow_left₀ hE he 2).trans ?_
    have ht := sq_nonneg (a*m-A*√(j/n))
    rw [sub_sq,mul_pow A,sq_sqrt (by positivity)] at ht
    rw [add_sq,mul_pow A,sq_sqrt (by positivity)]
    linarith
  have hE' : n*E^2 ≤ 2*a^2*(n*m^2)+2*A^2*j := by
    have hh := mul_le_mul_of_nonneg_left hsq hn.le
    rw [mul_add,mul_left_comm n (2*A^2),mul_div_cancel₀ _ hn.ne'] at hh
    linarith
  have hbound : d*(n*E^2+(G*√j)^2) ≤ τ*(1-τ)/16 * (n*m^2) := by
    rw [mul_pow,sq_sqrt hj'.le]
    have hc : e*(2*a^2+2*A^2+G^2+1) = τ*(1-τ)/16 :=
      div_mul_cancel₀ _ (by positivity)
    have hsum : 0 ≤ 2*a^2*(n*m^2) := by positivity
    have hh := mul_le_mul_of_nonneg_left hE' hd₀
    have he' : 0 ≤ e*(n*m^2) := mul_nonneg hpos.le (by positivity)
    rw [← hc]
    linarith only [hh,he',mul_le_mul_of_nonneg_right hd' hsum,
      mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2*A^2 + G^2 by positivity)]
  have hp := mul_pos hτ.1 (sub_pos.mpr hτ.2)
  calc
    _ ≤ (n*(τ*(1-τ)/16 * (n*m^2))) / (n*(τ*(1-τ)*√j)) :=
      div_le_div_of_nonneg_right (by
        linarith only [mul_le_mul_of_nonneg_left hbound hn.le]) (by positivity)
    _ = _ := by field_simp; exact mul_div_cancel_left₀ _ hp.ne'

end
end AHT.Power
