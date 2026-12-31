import AHT.Common.Walsh.Axis
import AHT.Common.Pairing.Endpoints

/-! Extending a test column by zero on an arbitrary dyadic cell, with its
prescribed weight even when constructed at a finer common depth. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}

def pushAxis (a : Fin (2^q)) : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun f := ⟨fun x => f ((2:ℝ)^q*x-a.val),by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem push_trunc (a : Fin (2^q)) (κ j k : ℕ) :
    pushAxis a (trunc κ (grid j k)) =
      ((2:ℝ)^q)^κ • trunc κ (grid (q+j) (a.val*2^j+k)) := by
  ext x
  change max ((2:ℝ)^q*x-a.val-grid j k) 0 ^κ =
    _ * max (x-grid (q+j) (a.val*2^j+k)) 0 ^κ
  rw [← mul_pow,mul_max_of_nonneg _ _ (by positivity),mul_zero,grid,grid,pow_add,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 2
  field_simp
  ring

theorem strict_index [NeZero κ] (h : κ ≤ (digits (m-κ)).card) : κ < m := by
  by_contra! he
  simp [Nat.sub_eq_zero_of_le he,digits,NeZero.ne κ] at h

variable [NeZero κ]

theorem push_piece (a : Fin (2^q)) (hk : k ≤ 2^j) :
    rep (pushAxis a (trunc κ (grid j k))) ∈ spline κ (q+j) := by
  rw [push_trunc,map_smul]
  apply smul_mem
  have ha : a.val * 2^j + k ≤ 2^(q+j) := by
    rw [pow_add]
    exact (Nat.add_le_add_left hk _).trans ((Nat.succ_mul a.val (2^j)) ▸
      Nat.mul_le_mul_right (2^j) a.isLt)
  rcases ha.eq_or_lt with h | h
  · rw [h,trunc_last]
    exact zero_mem _
  · rcases Nat.eq_zero_or_pos (a.val*2^j+k) with he | hp
    · rw [he,trunc_first]
      exact spline_of_raw (raw_power le_rfl _)
    · exact spline_of_raw (raw_grid _ ⟨hp,h⟩)

theorem push_factor (a : Fin (2^q)) (h : κ ≤ (digits (m-κ)).card)
    (hm : m-κ < 2^L) :
    rep (pushAxis a (factor κ L m)) ∈ spline κ (q+depthOf κ m) := by
  rw [factor,if_neg (strict_index h).not_gt,
    ← refined κ (depth_covers κ m) (depth_min hm),primitive_grid]
  simp only [map_smul,map_sum,map_sub]
  apply smul_mem
  refine sum_mem fun i _ => ?_
  exact smul_mem _ _ (sub_mem (push_piece a i.isLt.le) (push_piece a i.isLt))

theorem support_factor (h : κ ≤ (digits (m-κ)).card) (hm : m-κ < 2^L)
    {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) : factor κ L m x = 0 := by
  rw [factor,if_neg (strict_index h).not_gt,ContinuousMap.smul_apply,smul_eq_mul]
  apply mul_eq_zero_of_right
  rcases hx with hx | hx
  · exact primitive_left _ _ hx
  · exact primitive_right (by rwa [digitSet_card hm]) hx

theorem push_disjoint {a b : Fin (2^q)} (hne : a ≠ b)
    (h : κ ≤ (digits (m-κ)).card) (hm : m-κ < 2^L)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    pushAxis a (factor κ L m) ((b.val+x)/(2:ℝ)^q) = 0 := by
  change factor κ L m ((2:ℝ)^q*((b.val+x)/(2:ℝ)^q)-a.val) = 0
  rw [mul_div_cancel₀ _ (by positivity)]
  apply support_factor h hm
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from mt Fin.ext hne) with hab | hba
  · right
    have hh : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast hab
    linarith [hx.1]
  · left
    have hh : (b.val:ℝ)+1 ≤ a.val := by exact_mod_cast hba
    linarith [hx.2]

end AHT.Common.Pairing.Walsh
