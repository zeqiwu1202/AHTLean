import AHT.Common.Pairing.Primitive
import AHT.Common.Pairing.FiniteDifferences
import Mathlib.Data.Fin.Rev

/-! # Exact cancellation of endpoint terms for the dyadic primitives -/

namespace AHT.Common.Pairing.Walsh
noncomputable section
open Finset AHT.Common.BRS AHT.Common.Spline

variable {L κ m : ℕ}

theorem digitSet_card (hm : m < 2^L) : (digitSet L m).card = (digits m).card := by
  refine card_bij (fun j _ => j.val) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Fin.ext h) ?_
  exact fun i hi => ⟨⟨i,digit_lt hm hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem sum_reversed (i : Fin (2^L)) :
    ∑ j : Fin L, (if bits i j then (2:ℝ)^j.rev.val else 0) = i.val := by
  have h : (range L).filter (fun j => i.val.testBit j = true) = digits i.val := by
    ext j
    rw [mem_filter,mem_range,show j ∈ digits i.val ↔ i.val.testBit j = true from
      List.mem_toFinset.trans Nat.mem_bitIndices]
    exact and_iff_right_of_imp fun hj => digit_lt i.isLt
      (List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr hj))
  refine (Equiv.sum_comp (Fin.revPerm (n := L)) (fun j =>
    if i.val.testBit j.val then (2:ℝ)^j.val else 0)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val.testBit j then (2:ℝ)^j else 0),
    ← sum_filter,h]
  exact_mod_cast sum_toFinset_bitIndices_two_pow i.val

def weights (L : ℕ) (j : Fin L) := (2:ℝ)^j.rev.val / ((2^L:ℕ):ℝ)

theorem weights_pos (j : Fin L) : 0 < weights L j := by unfold weights; positivity

theorem residual_bits (i : Fin (2^L)) :
    residual (weights L) (bits i) = ∑ j, weights L j - i.val / ((2^L:ℕ):ℝ) := by
  rw [← sum_reversed i,Finset.sum_div,← Finset.sum_sub_distrib,residual]
  exact Finset.sum_congr rfl fun j _ => by cases bits i j <;> simp [weights]

def differences (L m n : ℕ) (x : ℝ) :=
  ∑ i : Fin (2^L), value m i * ((x - i.val / ((2^L:ℕ):ℝ))^n -
    (x - ((i.val+1:ℕ):ℝ)/ ((2^L:ℕ):ℝ))^n)

def base (L : ℕ) (x : ℝ) := x - (∑ j, weights L j) - ((2^L:ℕ):ℝ)⁻¹

theorem differences_eq (L m n : ℕ) (x : ℝ) :
    differences L m n x = stepSum (digitSet L m) (weights L) (base L x) ((2^L:ℕ):ℝ)⁻¹ n := by
  unfold stepSum
  rw [← Equiv.sum_comp (bitEquiv L)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = value m i * (((base L x + residual (weights L) (bits i)) + _)^n -
    (base L x + residual (weights L) (bits i))^n)
  rw [residual_bits,base,Nat.cast_add,Nat.cast_one]
  congr 3 <;> ring

theorem differences_zero (hm : κ ≤ (digitSet L m).card) (x : ℝ) :
    differences L m κ x = 0 := by
  rw [differences_eq]
  exact step_lower (power_signed _ _ _ (fun j _ => weights_pos j)).1 _ hm

theorem differences_pos (hm : (digitSet L m).card = κ) (x : ℝ) :
    0 < differences L m (κ+1) x := by
  rw [differences_eq,← hm]
  obtain ⟨h,ht⟩ := power_signed (digitSet L m) (weights L) (base L x)
    (fun j _ => weights_pos j)
  exact step_top h ht (by positivity)

theorem primitive_left [NeZero κ] (L m : ℕ) {x : ℝ} (hx : x ≤ 0) :
    primitive κ L m x = 0 := by
  rw [primitive,ContinuousMap.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
  rw [trunc_left (hx.trans (by positivity)),trunc_left (hx.trans (by positivity)),sub_zero,mul_zero]

theorem primitive_right (hm : κ ≤ (digitSet L m).card) {x : ℝ} (hx : 1 ≤ x) :
    primitive κ L m x = 0 := by
  refine Eq.trans ?_ (differences_zero hm x)
  rw [primitive,ContinuousMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have h (n : ℕ) (hn : n ≤ 2^L) : (n:ℝ) / ((2^L:ℕ):ℝ) ≤ x :=
    ((div_le_one (by positivity : 0 < ((2^L:ℕ):ℝ))).mpr (Nat.cast_le.mpr hn)).trans hx
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
  rw [trunc_right (h i.val i.isLt.le),trunc_right (h (i.val+1) i.isLt)]

end
end AHT.Common.Pairing.Walsh
