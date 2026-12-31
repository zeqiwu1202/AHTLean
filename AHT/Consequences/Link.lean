import AHT.Geometry.Augmented
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # From an exact operator link to the smallest finite-sieve singular value

The link basis is numbered from zero in Lean. The corresponding link
weights are ν 1, ν 2, … . Compatibility is equality of the sieve span
with the initial basis span and allows arbitrary rotations.
-/

namespace AHT.Consequences
noncomputable section

open Spectral Submodule
open scoped RealInnerProductSpace

variable {E F H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def bestError (B : F →ₗᵢ[ℝ] G) (x : G) := ⨅ y, ‖x - B y‖

section Project
variable [FiniteDimensional ℝ F] [CompleteSpace G]

theorem exact_error (B : F →ₗᵢ[ℝ] G) (x : G) :
    bestError B x = ‖residual B x‖ := by
  refine le_antisymm (ciInf_le (f := fun y => ‖x - B y‖)
    ⟨0,by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩ (analysisMap B x)) ?_
  apply le_ciInf
  intro y
  have h := residual_contraction B (x - B y)
  rwa [map_sub,residual_synth,sub_zero] at h

/-- The usual uniform approximation inequality implies the weak
projection inequality, with coefficient one on the original norm. -/
theorem projection_lower (B : F →ₗᵢ[ℝ] G) (x : G) {δ : ℝ} (h : bestError B x ≤ δ) :
    ‖x‖ - δ ≤ ‖projector B x‖ := by
  rw [exact_error] at h
  have hh : ‖x‖ ≤ ‖x - projector B x‖ + ‖projector B x‖ := norm_le_norm_sub_add _ _
  change ‖x - projector B x‖ ≤ δ at h
  linarith

theorem analysis_bounds (B : F →ₗᵢ[ℝ] G) (x : G) :
    ‖x‖ - bestError B x ≤ ‖analysisMap B x‖ ∧ ‖analysisMap B x‖ ≤ ‖x‖ := by
  refine ⟨(projection_lower B x le_rfl).trans_eq (B.norm_map _),?_⟩
  exact le_of_sq_le_sq (by linarith [split_norm B x,sq_nonneg ‖residual B x‖]) (norm_nonneg _)

end Project

variable (e : HilbertBasis ℕ ℝ H) (ν : ℕ → ℝ)

def initial (J : ℕ) := span ℝ (e '' Set.Iio J)

def weighted (x : H) := ∑' j, (ν (j+1))^2 * ⟪x,e j⟫^2

theorem weighted_single (j : ℕ) : weighted e ν (e j) = ν (j+1)^2 := by
  rw [weighted,tsum_eq_single j]
  · rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one,one_pow,one_pow,mul_one]
  · intro i hi
    rw [e.orthonormal.inner_eq_zero hi.symm,zero_pow (by decide : 2 ≠ 0),mul_zero]

theorem tail_zero {J : ℕ} {x : H} (hx : x ∈ initial e J) {j : ℕ} (hj : J ≤ j) :
    ⟪x,e j⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    exact e.orthonormal.inner_eq_zero (lt_of_lt_of_le hi hj).ne
  | zero => exact inner_zero_left _
  | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
  | smul _ _ _ ha => rw [real_inner_smul_left,ha,mul_zero]

theorem weighted_lower {J : ℕ} {x : H} (hx : x ∈ initial e J)
    (hp : 0 < ν J) (hn : AntitoneOn ν (Set.Ici 1)) :
    ν J ^ 2 * ‖x‖^2 ≤ weighted e ν x := by
  have h0 (j : ℕ) (hj : j ∉ Finset.range J) : ⟪x,e j⟫ = 0 :=
    tail_zero e hx (not_lt.mp (mt Finset.mem_range.mpr hj))
  have h := e.tsum_inner_mul_inner x x
  rw [tsum_eq_sum (s := Finset.range J) (by intro j hj; rw [h0 j hj,zero_mul]),
    real_inner_self_eq_norm_sq] at h
  rw [← h,Finset.mul_sum,weighted,tsum_eq_sum (s := Finset.range J)
    (by intro j hj; rw [h0 j hj,zero_pow (by decide : 2 ≠ 0),mul_zero])]
  refine Finset.sum_le_sum fun j hj => ?_
  have hle : j+1 ≤ J := Finset.mem_range.mp hj
  have ht : ν J ≤ ν (j+1) := hn (show 1 ≤ j+1 by omega) (show 1 ≤ J by omega) hle
  rw [real_inner_comm x (e j),← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ht 2) (sq_nonneg _)

end
end AHT.Consequences
