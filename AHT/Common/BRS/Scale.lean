import AHT.Common.BRS.Cutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform constants in the upper and lower approximation to J^(-a/d).
The rate parameter v is a/d. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}
open Real

def decay (v : ℝ) (N : ℕ) := (N:ℝ)^(-v)

theorem decay_band [NeZero d] (a : ℝ) :
    decay (a / d) (2^(q*d)) = (2:ℝ)^(-a*q) := by
  unfold decay
  push_cast
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  push_cast
  have : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  field_simp

theorem decay_unit {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) :
    decay v n ∈ Set.Ioc (0:ℝ) 1 := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_pos_of_pos (by positivity) _,
    Real.rpow_le_one_of_one_le_of_nonpos this (neg_nonpos.mpr hv)⟩

theorem decay_compare {v : ℝ} (hv : 0 ≤ v) {n m C : ℕ} (hn : 0 < n)
    (hh : n ≤ C*m) : decay v m ≤ (C:ℝ)^v * decay v n := by
  have h : 0 < (C:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right (hn.trans_le hh)
  have h' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ := Real.rpow_le_rpow_of_nonpos h' (show (n:ℝ) ≤ C*(m:ℝ) by exact_mod_cast hh)
    (neg_nonpos.mpr hv)
  rw [mul_rpow h.le (by positivity), Real.rpow_neg h.le, inv_mul_le_iff₀
    (Real.rpow_pos_of_pos h v)] at h₁
  exact h₁

structure Levels where
  base : ℕ
  step : ℕ
  pos : 0 < step
  h : ℕ

namespace Levels
variable (s : Levels)

def depth (i : ℕ) := s.base + i*s.step
def volume (d i : ℕ) := 2^(s.depth i*d)
def cover (κ d : ℕ) := factor κ d s.h * (s.volume d 0 + 2^(s.step*d))
def level (κ d i : ℕ) := band κ d s.h (s.depth i)

theorem volume_succ (d i : ℕ) : s.volume d (i+1) = 2^(s.step*d)*s.volume d i := by
  unfold volume depth
  rw [← pow_add]
  congr 1
  ring

theorem bracket (κ d n : ℕ) [NeZero d] :
    n ≤ s.cover κ d ∨ ∃ i, #(complete κ d (s.level κ d i)) ≤ n ∧
      n ≤ s.cover κ d * s.volume d i := by
  let C := factor κ d s.h
  have hp : 0 < C := by unfold C factor; positivity
  have h : ∃ k, n < C*s.volume d k := by
    have hl : n ≤ s.depth n*d :=
      (Nat.le_mul_of_pos_right _ s.pos).trans ((Nat.le_add_left _ s.base).trans
        (Nat.le_mul_of_pos_right _ (NeZero.pos d)))
    exact ⟨n, (hl.trans_lt Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ hp)⟩
  have hu := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hu
    exact Or.inl (hu.le.trans (Nat.mul_le_mul_left C (Nat.le_add_right _ _)))
  | succ i =>
    have hi := Nat.find_min h (show i < Nat.find h by omega)
    refine Or.inr ⟨i,(band_size κ d s.h (s.depth i)).2.trans (le_of_not_gt hi),?_⟩
    rw [he,volume_succ,← Nat.mul_assoc] at hu
    exact hu.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.le_add_left _ _)))

theorem cover_pos (κ d : ℕ) : 0 < s.cover κ d := by
  unfold cover factor volume
  positivity

end Levels
end AHT.Common.BRS
