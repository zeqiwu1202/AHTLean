import AHT.Common.Pairing.Binary
import AHT.Common.Pairing.Truncated

/-! # The explicit k-fold integrals of dyadic Walsh functions

One interval with value ε contributes ε times the difference of
truncated powers at its two endpoints, divided by k factorial.
-/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open Set Grid AHT.Common.Spline

variable {q κ L : ℕ}

def primitive (κ L m : ℕ) : C(ℝ,ℝ) :=
  ∑ i : Fin (2^L), value m i • (trunc κ (i.val / ((2^L:ℕ):ℝ)) -
    trunc κ ((i.val+1:ℕ) / ((2^L:ℕ):ℝ)))

def primitiveCoeff (κ m : ℕ) (a : Fin (2^L)) (j : Fin q) (k : Fin (κ+1)) :=
  ∑ i : Fin (2^L), value m i * (pieceCoeff a j i.val k - pieceCoeff a j (i.val+1) k)

theorem primitive_piece [NeZero κ] (m : ℕ) (a : Fin (2^L)) (j : Fin q)
    {x : ℝ} (hx : x ∈ parent j) :
    primitive κ L m (point a j x) =
      ∑ k, primitiveCoeff κ m a j k * x^k.val := by
  rw [primitive,ContinuousMap.sum_apply]
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,trunc_piece a j _ hx,
    ← Finset.sum_sub_distrib,Finset.mul_sum,primitiveCoeff,Finset.sum_mul,sub_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem primitive_top (m : ℕ) (a : Fin (2^L)) (j : Fin q) :
    primitiveCoeff κ m a j (Fin.last κ) =
      ((((2^L:ℕ):ℝ)*q)^κ)⁻¹ * value m a := by
  rw [primitiveCoeff,Finset.sum_eq_single a]
  · simp [piece_top,mul_comm]
  · intro i _ hi
    have he : i.val+1 ≤ a.val ↔ i.val ≤ a.val := by
      have : i.val ≠ a.val := mt Fin.ext hi
      omega
    simp [piece_top,he]
  · simp

def factor (κ L m : ℕ) : C(ℝ,ℝ) :=
  ((order κ m).val.factorial : ℝ)⁻¹ •
    (if m < κ then power m else primitive κ L (m-κ))

def factorCoeff (κ m : ℕ) (a : Fin (2^L)) (j : Fin q) (k : Fin (κ+1)) :=
  ((order κ m).val.factorial : ℝ)⁻¹ *
    (if m < κ then entry (offset a j 0) (order κ m) k.val
     else primitiveCoeff κ (m-κ) a j k)

theorem factor_piece [NeZero κ] (m : ℕ) (a : Fin (2^L)) (j : Fin q)
    {x : ℝ} (hx : x ∈ parent j) :
    factor κ L m (point a j x) =
      ∑ k, factorCoeff κ m a j k * x^k.val := by
  rw [factor,ContinuousMap.smul_apply,smul_eq_mul]
  simp only [factorCoeff,mul_assoc,← Finset.mul_sum]
  congr 1
  by_cases h : m < κ
  · simp only [if_pos h]
    exact (show (point a j x)^m = _ by
      simpa [order,min_eq_right h.le] using power_piece a j (order κ m) x)
  · simp only [if_neg h]
    exact primitive_piece _ _ _ hx

def scaleFactor (L q : ℕ) (k : Fin (κ+1)) :=
  (k.val.factorial:ℝ)⁻¹ * ((((2^L:ℕ):ℝ)*q)^k.val)⁻¹

theorem scaleFactor_nonzero (L : ℕ) (hq : 0 < q) (k : Fin (κ+1)) :
    scaleFactor L q k ≠ 0 := by
  have := Nat.factorial_pos k.val
  unfold scaleFactor
  positivity

theorem factor_top (κ m : ℕ) (a : Fin (2^L)) (j : Fin q) :
    factorCoeff κ m a j (order κ m) = scaleFactor L q (order κ m) * value (m-κ) a := by
  rw [factorCoeff,scaleFactor,mul_assoc]
  by_cases h : m < κ
  · rw [if_pos h,entry_self,Nat.cast_mul,Nat.sub_eq_zero_of_le h.le,value_zero,mul_one]
  · have he : order κ m = Fin.last κ := Fin.ext (min_eq_left (le_of_not_gt h))
    rw [if_neg h,he,primitive_top,Fin.val_last]

theorem factor_higher (κ m : ℕ) (a : Fin (2^L)) (j : Fin q)
    {k : Fin (κ+1)} (hk : order κ m < k) : factorCoeff κ m a j k = 0 := by
  have h : m < κ := by
    have := Fin.lt_def.mp hk
    simp only [order] at this
    omega
  rw [factorCoeff,if_pos h,entry_gt _ _ _ (Fin.lt_def.mp hk),mul_zero]

theorem factor_zero [NeZero κ] (L : ℕ) (x : ℝ) : factor κ L 0 x = 1 := by
  simp [factor,order,NeZero.pos κ,power]

end
end AHT.Common.Pairing.Walsh
