import AHT.Power.LinearEnvelope

/-!
# Uniform deterministic criterion for the linear term
-/

namespace AHT.Power.Linear

noncomputable section
open Real

variable {q L δ A B D m : ℝ} {n J : ℕ}

theorem envelope_nonneg (hd : 0 < δ) (hd' : δ ≤ 1) (hm : 1 ≤ m) (p : ℝ) :
    0 ≤ envelope (m*δ) (δ^2) p := by
  have hm' := zero_lt_one.trans_le hm
  unfold envelope sumRate
  split
  next hp =>
    rw [if_neg hp.ne']
    have : 0 < 1-(2:ℝ)^(-p) := sub_pos.mpr
      (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith))
    positivity
  next hp =>
    split
    next he =>
      have hlog : 0 ≤ log (2/δ^2) := log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))
      have : 0 < log 2 := log_pos (by norm_num)
      positivity
    next he =>
      have : 0 < (2:ℝ)^(-p)-1 :=
        sub_pos.mpr (one_lt_rpow (by norm_num) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) he)))
      positivity

def multiplier (q L A D : ℝ) :=
  8*A*√D*decreasing (1-q/2) + 8*A*D*√L*second (1-q) +
    4*A*cost q L + A*netCost q L

theorem criterion (s : Scale q L n J δ) (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hm : 1 ≤ m) (hm' : 16 * multiplier q L A (D*(2*(1+B))^q) ≤ m) :
    relativeTest A D q B n J (m*δ) (δ^2) (level n) := by
  let D' := D * (2 * (1+B))^q
  have hD' : 0 ≤ D' := by unfold D'; positivity
  have hq := s.hq
  have hq' := s.hq'
  have hd := s.hd
  have hL := s.hL
  have hm0 := zero_lt_one.trans_le hm
  have h₁ : 8*(A/√n)*√D'*envelope (m*δ) (δ^2) (1-q/2) ≤
      8*A*√D'*decreasing (1-q/2) * m * δ^2 := by
    have h := positive (a := 1+q/2) (p := 1-q/2) hd s.hd' hm
      (by linarith) (by linarith) (by linarith)
    have hh := (mul_le_mul_of_nonneg_right (inv_root s)
      (envelope_nonneg hd s.hd' hm (1-q/2))).trans h
    have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*A*√D' by positivity)
    simp only [div_eq_mul_inv,one_mul] at hb ⊢
    linarith only [hb]
  have h₂ : 8*(A*√J/n)*D'*envelope (m*δ) (δ^2) (1-q) ≤
      8*A*D'*√L*second (1-q) * m * δ^2 := by
    have h := mul_le_mul_of_nonneg_left (second_term hd s.hd' hm hq hq') (sqrt_nonneg L)
    rw [← mul_assoc] at h
    have hh := (mul_le_mul_of_nonneg_right (coefficient s)
      (envelope_nonneg hd s.hd' hm (1-q))).trans h
    have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*A*D' by positivity)
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [hb]
  have h₃ := mul_le_mul_of_nonneg_right (level_budget s hA) (show 0 ≤ m*δ by positivity)
  have hnet : 0 ≤ netCost q L := by
    have hh : 0 ≤ penalty q := sq_nonneg _
    have hl : 0 ≤ log 5 := log_nonneg (by norm_num)
    unfold netCost cost base
    positivity
  have h₄ := mul_le_mul_of_nonneg_left ((terminal_budget s hA).trans
    (le_mul_of_one_le_right (mul_nonneg hA.le hnet) hm)) (sq_nonneg δ)
  have h₅ := mul_le_mul_of_nonneg_right hm' (show 0 ≤ m*δ^2 by positivity)
  change 16*multiplier q L A D' * _ ≤ _ at h₅
  unfold multiplier at h₅
  unfold relativeTest relativeNumerator terminalSize scoreTail
  change 8*(A/√n)*√D'*_ + 8*(A*√J/n)*D'*_ + _ + _ ≤ _
  linarith only [h₁,h₂,h₃,h₄,h₅]

end
end AHT.Power.Linear
