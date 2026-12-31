import AHT.Power.PaperDirections

/-! The two terms at which a strict power comparison would fail. -/
namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology Blocks Empirical

variable {n j l : ℕ} {B C A d w F : ℝ}

theorem rough_critical (hn : 0 < n) (hj : 0 < j) (hl : 0 < log n)
    (hd : 0 < d) (hw : 0 < w) (hB : 0 ≤ B) (hF : 0 < F)
    (_hA : 0 ≤ A) (ha : A ≤ F*√n*√j) (he : eta l ≤ (w/√j/log n)^2) :
    let t := 2*log 5+1
    60*A*(√(width j)*(2*√(2*blockTime n j*n*((2*(B+1))*eta l)))) /
        (n*(d*√j)) / w ≤ (120*F*√(4*t*(2*(B+1)))/d)/log n := by
  intro t
  have ht : 0 < t := by
    unfold t; linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 5)]
  have he' := eta_pos l
  have hroot : √(width j)*√(2*blockTime n j*n*((2*(B+1))*eta l)) ≤
      √(4*t*(2*(B+1)))*√n*√j*√(eta l) := by
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity),← sqrt_mul (by positivity),
      ← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    change (width j:ℝ)*(2*(t*√j)*n*((2*(B+1))*eta l)) ≤ _
    refine (mul_le_mul_of_nonneg_right (width_bound hj).2.2 (by positivity)).trans_eq ?_
    linear_combination 4*t*n*(2*(B+1))*eta l * sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
  have hu := sqrt_le_sqrt he
  rw [sqrt_sq (by positivity)] at hu
  rw [show ∀ x y z : ℝ, 60*x*(y*(2*z)) = 120*x*(y*z) by intros; ring]
  have hb := hroot.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 120))
      hb (by positivity) (by positivity)) (by positivity)) hw.le).trans_eq ?_
  field_simp
  ring_nf
  rw [sq_sqrt (Nat.cast_nonneg _)]

theorem smooth_critical (hn : 0 < n) (hj : 0 < j) (hl : 0 < log n)
    (hd : 0 < d) (hw : 0 < w) (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : 0 < F)
    (hA : 0 ≤ A) (ha : A ≤ F*√n*√(log n)) (he : eta l ≤ w/√n/log n) :
    let H := B+1
    2*(countThreshold B n l*(C*√j*A) + |(n:ℝ)-1| *(B*eta l*(√j*A))) /
        (n*(d*√j)) / w ≤ (2*(H*C+B)*F/d)/√(log n) := by
  intro H
  have he' := eta_pos l
  have hp : 0 ≤ H := by
    unfold H; positivity
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : |(n:ℝ)-1| ≤ n := by rw [abs_of_nonneg (by linarith)]; linarith
  have hu : countThreshold B n l*(C*√j*A) + |(n:ℝ)-1| *(B*eta l*(√j*A)) ≤
      (H*C+B)*n*eta l*√j*A := by
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₀ (by positivity))).trans_eq ?_
    unfold H countThreshold; ring
  have hb := hu.trans (show (H*C+B)*n*eta l*√j*A ≤
      (H*C+B)*n*(w/√n/log n)*√j*(F*√n*√(log n)) by gcongr)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    (by positivity)) hw.le).trans_eq ?_
  field_simp
  ring_nf
  rw [sq_sqrt hl.le]
