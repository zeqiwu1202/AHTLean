import Mathlib.Analysis.SpecificLimits.Normed
import AHT.Common.BRS.Counts

/-! All constants in the relative dimension estimates are independent
of the depth of the dyadic cube. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}
open Filter

theorem sparse_small (κ C : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * loss κ m ≤ m := by
  let D := 8*C*(κ+1)
  have hp : 0 < (1:ℝ)/((D:ℝ)+1) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt (κ-1) (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds hp))
  filter_upwards [eventually_ge_atTop (2^N)] with m hm
  have hm' : 0 < 2*m := by have := (Nat.pow_pos (by decide : 0 < 2)).trans_le hm; omega
  let n := Nat.log 2 (2*m)+2
  have hN' : N ≤ n := (Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^N ≤ 2*m by omega)).trans (Nat.le_add_right _ _)
  have he : (n:ℝ)^(κ-1)/2^n < 1/((D:ℝ)+1) := hN n hN'
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at he
  have hu : (D+1)*n^(κ-1) < 2^n := by exact_mod_cast he
  have hl : 2^n ≤ 8*m := by
    unfold n
    rw [pow_add]
    have := Nat.pow_log_le_self 2 hm'.ne'
    omega
  have hd : loss κ m ≤ (κ+1)*n^(κ-1) := by
    have hn : 0 < n := by unfold n; omega
    have hh := Nat.mul_le_mul_left κ (show 1 ≤ n^(κ-1) from Nat.pow_pos hn)
    unfold loss
    rw [Nat.add_mul,one_mul]
    change κ+n^(κ-1) ≤ _
    omega
  have h := Nat.mul_le_mul_left (8*C) hd
  rw [← Nat.mul_assoc] at h
  have he' := (h.trans (Nat.mul_le_mul_right _ (Nat.le_succ D))).trans (hu.le.trans hl)
  rw [Nat.mul_assoc] at he'
  omega

theorem scale_lower (κ d q t : ℕ) [NeZero d] :
    (t/2^q)^d * (2^q)^d ≤ d^d * #(complete κ d t) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (complete_bounds κ d t).1)
  rw [← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left ((Nat.div_mul_le_self _ _).trans
    (Nat.lt_mul_div_succ t (NeZero.pos d)).le) _

def extra (κ d m : ℕ) := d*(loss κ m*((κ+5)*m)^(d-1))

theorem absorb (κ d : ℕ) [NeZero d] :
    ∃ M : ℕ, 0 < M ∧ ∀ q t : ℕ, M ≤ t/2^q →
      100 * extra κ d (t/2^q) * (2^q)^d ≤ #(complete κ d t) := by
  let C := d^d * 100 * d * (κ+5)^(d-1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (sparse_small κ C)
  refine ⟨M+1,Nat.succ_pos _,fun q t hh => ?_⟩
  let m := t/2^q
  have ha := hM m (Nat.le_of_succ_le hh)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^d from Nat.pow_pos (NeZero.pos _))
  apply le_trans _ (scale_lower κ d q t)
  calc
    _ = (C * loss κ m) * m^(d-1) * (2^q)^d := by
      unfold extra C m
      rw [mul_pow]
      ring
    _ ≤ m * m^(d-1) * (2^q)^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos d)]

theorem extra_local (κ d m : ℕ) (hm : 0 < m) : error κ d m ≤ extra κ d m := by
  have hh := Nat.mul_le_mul_left κ hm
  unfold error extra
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.add_mul]
  omega

theorem extra_global (κ d q t : ℕ) (hm : 0 < t/2^q) :
    d*(loss κ (t/2^q)*(2*t+1)^(d-1)) ≤ extra κ d (t/2^q)*(2^q)^d := by
  let m := t/2^q
  have hp := Nat.pow_pos (n := q) (by decide : 0 < 2)
  have ht : 2*t+1 ≤ (κ+5)*m*2^q := by
    have he : t < 2^q*(m+1) := Nat.lt_mul_div_succ _ hp
    have hx : 2^q ≤ 2^q*m := Nat.le_mul_of_pos_right _ hm
    rw [Nat.mul_add,mul_one] at he
    rw [Nat.mul_assoc,mul_comm m,Nat.add_mul]
    omega
  unfold extra
  rw [Nat.mul_assoc, Nat.mul_assoc (loss _ _)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_left ht _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.sub_le _ _))

end AHT.Common.BRS
