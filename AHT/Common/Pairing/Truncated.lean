import AHT.Common.Pairing.Binomial
import AHT.Common.Spline.Continuous

/-! # A truncated power on a selected child interval -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open Set AHT.Common.Spline Grid

variable {N q κ : ℕ}

def point (a : Fin N) (j : Fin q) (x : ℝ) := ((a.val:ℝ) + ((j.val:ℝ)+x)/q)/N

def offset (a : Fin N) (j : Fin q) (h : ℕ) : Fin (N*q) :=
  ⟨(a.val-h)*q+j.val,by
    have hh : a.val-h+1 ≤ N := by omega
    exact (Nat.add_lt_add_left j.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q hh)⟩

theorem subtract_knot (a : Fin N) (j : Fin q) (x : ℝ) {h : ℕ} (hh : h ≤ a.val) :
    point a j x - h/(N:ℝ) = (((offset a j h).val:ℝ)+x)/(N*q:ℝ) := by
  have hN : 0 < N := Nat.zero_lt_of_lt a.isLt
  have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
  unfold point offset
  dsimp only
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hh]
  field_simp
  ring

/-- In coordinates normalized on child j this interval describes the
entire parent interior. -/
def parent (j : Fin q) : Set ℝ := {x | ((j.val:ℝ)+x)/q ∈ Ioo (0:ℝ) 1}

theorem parent_open (j : Fin q) : IsOpen (parent j) :=
  isOpen_Ioo.preimage (by fun_prop : Continuous (fun x : ℝ => ((j.val:ℝ)+x)/q))

theorem child_subset (j : Fin q) : Ioo (0:ℝ) 1 ⊆ parent j := by
  intro x hx
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val:ℝ)+1 ≤ q := by exact_mod_cast j.isLt
  exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hx.1) hq,
    (div_lt_one hq).mpr ((add_lt_add_right hx.2 _).trans_le hj)⟩

theorem point_mem (a : Fin N) (j : Fin q) {x : ℝ} (hx : x ∈ parent j) :
    point a j x ∈ Ioo (a.val/(N:ℝ)) ((a.val+1)/(N:ℝ)) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
  exact ⟨(div_lt_div_iff_of_pos_right hN).mpr (lt_add_of_pos_right _ hx.1),
    (div_lt_div_iff_of_pos_right hN).mpr (add_lt_add_right hx.2 _)⟩

def pieceCoeff (a : Fin N) (j : Fin q) (h : ℕ) (k : Fin (κ+1)) :=
  if h ≤ a.val then entry (offset a j h) (Fin.last κ) k.val else 0

theorem piece_top (a : Fin N) (j : Fin q) (h : ℕ) :
    pieceCoeff a j h (Fin.last κ) =
      if h ≤ a.val then (((N:ℝ)*q)^κ)⁻¹ else 0 := by
  unfold pieceCoeff
  rw [entry_self,Fin.val_last,Nat.cast_mul]

theorem trunc_piece [NeZero κ] (a : Fin N) (j : Fin q) (h : ℕ)
    {x : ℝ} (hx : x ∈ parent j) :
    trunc κ (h/(N:ℝ)) (point a j x) =
      ∑ k : Fin (κ+1), pieceCoeff a j h k * x^k.val := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
  obtain ⟨hl,hr⟩ := point_mem a j hx
  by_cases hh : h ≤ a.val
  · have hs := ((div_le_div_iff_of_pos_right hN).mpr (Nat.cast_le.mpr hh)).trans hl.le
    rw [trunc_right hs,subtract_knot a j x hh]
    simp only [pieceCoeff,if_pos hh,eval_entry,Fin.val_last,Nat.cast_mul]
  · have hh' : (a.val:ℝ)+1 ≤ h := by exact_mod_cast lt_of_not_ge hh
    have hs := hr.le.trans ((div_le_div_iff_of_pos_right hN).mpr hh')
    rw [trunc_left hs]
    simp [pieceCoeff,hh]

theorem power_piece (a : Fin N) (j : Fin q) (b : Fin (κ+1)) (x : ℝ) :
    point a j x ^ b.val = ∑ k : Fin (κ+1), entry (offset a j 0) b k.val * x^k.val := by
  rw [eval_entry,Nat.cast_mul,← subtract_knot a j x (Nat.zero_le _),Nat.cast_zero,zero_div,sub_zero]

end
end AHT.Common.Pairing.Walsh
