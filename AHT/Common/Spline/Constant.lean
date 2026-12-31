import AHT.Common.Spline.Products

/-! The leading BRS column is the constant one, and every later column
is exactly centered under the uniform marginal. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule AHT.LowerBound.Bump AHT.Common.Support
variable {d : ℕ}
open InnerProductSpace

theorem unit_mass : unitLaw.real univ = 1 := by
  simp [Measure.real,unitLaw]

theorem first_power (κ : ℕ) : basis κ 0 = rep 1 := by
  rw [basis,raw,if_pos (Nat.zero_le _)]
  congr 1

theorem norm_const : ‖rep 1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) one_pos.le).mp
  rw [← real_inner_self_eq_norm_sq,inner_eq]
  simp

theorem first_ψ (κ : ℕ) : rep (ψ κ 0) = rep 1 := by
  rw [ψ_rep,ortho,gramSchmidtNormed]
  have he : gramSchmidt ℝ (basis κ) 0 = rep 1 := (gramSchmidt_bot _ _).trans (first_power _)
  rw [he,norm_const]
  simp

theorem first_index (o : BRS.Order κ d) : o.e 0 = 0 := by
  let z : BRS.Index d := 0
  have he : BRS.total κ (o.e 0) ≤ BRS.total κ z := by
    simpa only [Equiv.apply_symm_apply] using o.mono (Nat.zero_le (o.e.symm z))
  have hh : BRS.total κ z = 0 := by simp [z,BRS.total,BRS.weight_zero]
  rw [hh] at he
  funext i
  have := BRS.position_le (κ := κ) (x := o.e 0) i
  exact Nat.eq_zero_of_le_zero (by omega)

def column (o : BRS.Order κ d) (i : ℕ) : C(Point d,ℝ) := product fun j => ψ κ (o.e i j)

theorem first_column (o : BRS.Order κ d) :
    cubeRep d (column o 0) = cubeRep d 1 := by
  apply embed_eq
  intro x hx
  unfold column
  rw [first_index]
  change (∏ i, ψ κ 0 (x i)) = (1:ℝ)
  exact Finset.prod_eq_one fun i _ => rep_agree (first_ψ κ) (show x i ∈ Icc (0:ℝ) 1 from
    ⟨hx.1 i,hx.2 i⟩)

theorem column_orth (o : BRS.Order κ d) [NeZero κ] :
    Orthonormal ℝ (fun i => cubeRep d (column o i)) :=
  (brs o).orth.comp o.e o.e.injective

theorem column_mean (o : BRS.Order κ d) [NeZero κ] {i : ℕ} (hi : i ≠ 0) :
    ∫ x, column o i x ∂uniformCube d = 0 := by
  have h : ⟪cubeRep d (column o i),cubeRep d (column o 0)⟫ = 0 :=
    (column_orth o).inner_eq_zero hi
  rw [first_column,cube_inner] at h
  simpa using h

end AHT.Common.Spline
