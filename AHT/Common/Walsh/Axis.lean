import AHT.Common.Walsh.Inverse
import AHT.Common.Pairing.TensorGrid

/-! Depth and cost of the last dyadic level used by each univariate factor. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}

def depthOf (κ k : ℕ) := if k ≤ κ then 0 else Nat.log 2 (k-κ)+1

theorem depth_covers (κ k : ℕ) : k-κ < 2^(depthOf κ k) := by
  rw [depthOf]
  split
  next h => simp [Nat.sub_eq_zero_of_le h]
  next => exact Nat.lt_pow_succ_log_self (by decide) _

theorem depth_min (h : k-κ < 2^L) : depthOf κ k ≤ L := by
  rw [depthOf]
  split
  · exact Nat.zero_le _
  · exact Nat.log_lt_of_lt_pow (by omega) h

theorem scaled_cost (h : k-κ < 2^(depthOf κ m - q)) : cost κ q k ≤ weight κ m := by
  by_cases hk : k ≤ κ
  · rw [cost,if_pos hk]
    exact Nat.zero_le _
  have hl := Nat.log_lt_of_lt_pow (by omega : k-κ ≠ 0) h
  rw [cost,if_neg hk,weight]
  unfold depthOf at hl
  split
  next hm => rw [if_pos hm] at hl; omega
  next hm =>
    rw [if_neg hm] at hl
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _

theorem expanded_cost (hm : κ < m) (h : k-κ < 2^(q + depthOf κ m)) :
    weight κ k ≤ cost κ q m := by
  rw [cost,if_neg hm.not_ge,weight]
  split
  · exact le_trans (by assumption : k ≤ κ) (Nat.le_add_right _ _)
  · have hl := Nat.log_lt_of_lt_pow (by omega : k-κ ≠ 0) h
    rw [depthOf,if_neg hm.not_ge] at hl
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _

theorem fits_depth (h : ∀ k, cost κ q k ≤ weight κ m → k-κ < 2^L) :
    depthOf κ m - q ≤ L := by
  by_contra! hn
  have he : κ + 2^L - κ < 2^(depthOf κ m-q) := by
    rw [Nat.add_sub_cancel_left]
    exact Nat.pow_lt_pow_right (by decide) hn
  simpa using h _ (scaled_cost he)

def axisSpace (κ L b q : ℕ) :=
  span ℝ ((fun k => rep (factor κ L k)) '' {k | cost κ q k ≤ b})

theorem prefactor {f : C(ℝ,ℝ)} {U : Submodule ℝ UnitSpace}
    (i : ℕ) (h : rep (((i.factorial : ℝ)⁻¹) • f) ∈ U) : rep f ∈ U := by
  have hp : (i.factorial : ℝ) ≠ 0 := by positivity
  simpa [map_smul,smul_smul,hp] using U.smul_mem (i.factorial:ℝ) h

theorem axis_contains [NeZero κ] (h : depthOf κ m - q ≤ L) :
    spline κ (depthOf κ m-q) ≤ axisSpace κ L (weight κ m) q := by
  have hs (k : ℕ) (hk : cost κ q k ≤ weight κ m) :
      rep (factor κ L k) ∈ axisSpace κ L (weight κ m) q := subset_span ⟨k,hk,rfl⟩
  apply from_primitives
  · intro i hi
    have hp := hs i (by simp [cost,hi.le])
    rw [factor,if_pos hi] at hp
    exact prefactor _ hp
  · intro n hn
    have hp := hs (κ+n) (scaled_cost (by rwa [Nat.add_sub_cancel_left]))
    rw [factor,if_neg (by omega),Nat.add_sub_cancel_left,← refined κ hn h] at hp
    exact prefactor _ hp

end AHT.Common.Pairing.Walsh
