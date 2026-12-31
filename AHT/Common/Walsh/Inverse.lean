import AHT.Common.Walsh.Refinement

/-! Invert the finite Walsh matrix and recover each truncated power by
summing its successive differences from the right edge of the interval. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}

theorem dual_value (a b : Fin (2^j)) :
    ∑ n : Fin (2^j), ((2:ℝ)^j)⁻¹ * value n.val a * value n.val b =
      if a = b then 1 else 0 := by
  let M : Matrix (Fin (2^j)) (Fin (2^j)) ℝ := Matrix.of fun n i => value n.val i
  let N : Matrix (Fin (2^j)) (Fin (2^j)) ℝ :=
    Matrix.of fun i n => ((2:ℝ)^j)⁻¹ * value n.val i
  have he : M*N = 1 := by
    ext i l
    simp only [M,N,Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply]
    simp_rw [mul_left_comm (value i.val _) (((2:ℝ)^j)⁻¹)]
    rw [← Finset.mul_sum]
    split
    next h =>
      subst l
      simp [← sq,value_sq]
    next h => rw [value_orth i.isLt l.isLt (mt Fin.ext h),mul_zero]
  have hh := congrArg (fun A => A a b) (mul_eq_one_comm.mp he)
  simpa [N,M,Matrix.mul_apply,Matrix.one_apply] using hh

theorem invert_primitive (κ : ℕ) (a : Fin (2^j)) :
    ∑ n : Fin (2^j), (((2:ℝ)^j)⁻¹ * value n.val a) • primitive κ j n.val =
      trunc κ (grid j a.val) - trunc κ (grid j (a.val+1)) := by
  simp only [primitive_grid,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,dual_value,ite_smul,one_smul,zero_smul]
  simp

theorem trunc_last [NeZero κ] (j : ℕ) :
    rep (trunc κ (grid j (2^j))) = 0 := by
  rw [← map_zero rep]
  apply embed_eq
  intro x hx
  exact trunc_left (hx.2.trans (show 1 ≤ grid j (2^j) by simp [grid]))

theorem trunc_first (κ j : ℕ) : rep (trunc κ (grid j 0)) = rep (power κ) := by
  apply embed_eq
  intro x hx
  rw [show grid j 0 = 0 by simp [grid],trunc_right hx.1,sub_zero]
  rfl

variable [NeZero κ] {U : Submodule ℝ UnitSpace}

theorem recover_trunc (h : ∀ n < 2^j, rep (primitive κ j n) ∈ U)
    (hm : m ≤ 2^j) : rep (trunc κ (grid j m)) ∈ U := by
  induction hm using Nat.decreasingInduction with
  | self => rw [trunc_last]; exact U.zero_mem
  | of_succ n hn ih =>
    have hd : rep (trunc κ (grid j n)) - rep (trunc κ (grid j (n+1))) ∈ U := by
      rw [← map_sub]
      have he := invert_primitive κ (j := j) ⟨n,hn⟩
      dsimp only at he
      rw [← he,map_sum]
      exact U.sum_mem fun i _ => by rw [map_smul]; exact U.smul_mem _ (h i.val i.isLt)
    exact (U.sub_mem_iff_left ih).mp hd

theorem from_primitives (hp : ∀ i < κ, rep (power i) ∈ U)
    (h : ∀ n < 2^j, rep (primitive κ j n) ∈ U) :
    spline κ j ≤ U := by
  apply spline_span
  · intro i hi
    rcases hi.eq_or_lt with he | hl
    · rw [he,← trunc_first κ j]
      exact recover_trunc h (Nat.zero_le _)
    · exact hp _ hl
  · exact fun _ hi => recover_trunc h hi.2.le

end AHT.Common.Pairing.Walsh
