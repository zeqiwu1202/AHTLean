import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic

/-! # Column subspaces, test ranges and the local matrix pencil -/

namespace AHT.Common.Pairing
noncomputable section
open Module

variable {ι E F G H : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

/-- Coordinates which can be nonconstant only on the cells in I. -/
def columns (B : ι → E →ₗ[ℝ] F) (I : Finset ι) :=
  ⨅ i, ⨅ _ : i ∉ I, LinearMap.ker (B i)

/-- The maps A are the transposed child coefficient maps in the text. -/
def rows (A : ι → G →ₗ[ℝ] H) (I : Finset ι) :=
  ⨆ i, ⨆ _ : i ∈ I, LinearMap.range (A i)

omit [Fintype ι] in
theorem mem_columns {B : ι → E →ₗ[ℝ] F} {I : Finset ι} {x : E} :
    x ∈ columns B I ↔ ∀ i ∉ I, B i x = 0 := by
  simp only [columns,Submodule.mem_iInf,LinearMap.mem_ker]

def pencil (M : E →ₗ[ℝ] H) (A : ι → G →ₗ[ℝ] H) (B : ι → E →ₗ[ℝ] F)
    (Z : ι → F →ₗ[ℝ] G) : E →ₗ[ℝ] H :=
  M + ∑ i, (A i).comp ((Z i).comp (B i))

variable (M : E →ₗ[ℝ] H) (A : ι → G →ₗ[ℝ] H) (B : ι → E →ₗ[ℝ] F)

theorem pencil_apply (Z : ι → F →ₗ[ℝ] G) (x : E) :
    pencil M A B Z x = M x + ∑ i, A i (Z i (B i x)) := by
  simp only [pencil,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply]

open Classical in
def active (u : E) : Finset ι := Finset.univ.filter (fun i => B i u ≠ 0)

theorem mem_active {i : ι} {u : E} : i ∈ active B u ↔ B i u ≠ 0 := by
  classical
  simp [active]

theorem inactive {u : E} {i : ι} (h : i ∉ active B u) : B i u = 0 :=
  not_not.mp (mt (mem_active B).mpr h)

end
end AHT.Common.Pairing
