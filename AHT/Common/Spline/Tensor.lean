import AHT.Common.Spline.Band
import AHT.Common.Support.Operator
import AHT.Common.BRS.Singular
import Mathlib.MeasureTheory.Integral.Pi

/-! Tensor products as elements of L² on the actual unit cube. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule AHT.LowerBound.Bump AHT.Common.Support
variable {d : ℕ}

abbrev cubeRep (d : ℕ) : C(Point d,ℝ) →ₗ[ℝ] CubeL2 d := embed volume isCompact_Icc

def product (f : Fin d → C(ℝ,ℝ)) : C(Point d,ℝ) :=
  ⟨fun x => ∏ i, f i (x i),by fun_prop⟩

def tensor (f : Fin d → C(ℝ,ℝ)) : CubeL2 d := cubeRep d (product f)

theorem cube_pi (d : ℕ) : uniformCube d = Measure.pi (fun _ : Fin d => unitLaw) := by
  unfold uniformCube cube unitLaw
  rw [volume_pi,← pi_univ_Icc,Measure.restrict_pi_pi]
  rfl

theorem cube_inner (f g : C(Point d,ℝ)) :
    ⟪cubeRep d f,cubeRep d g⟫ = ∫ x, f x * g x ∂uniformCube d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(cubeRep d f) =ᵐ[uniformCube d] f := embed_ae _ _
  have hg : ⇑(cubeRep d g) =ᵐ[uniformCube d] g := embed_ae _ _
  filter_upwards [hf,hg] with x hx hy
  rw [Real.inner_apply,hx,hy]

theorem tensor_inner (f g : Fin d → C(ℝ,ℝ)) :
    ⟪tensor f,tensor g⟫ = ∏ i, ⟪rep (f i),rep (g i)⟫ := by
  rw [tensor,tensor,cube_inner,cube_pi]
  simp_rw [inner_eq]
  change (∫ x : Point d, (∏ i, f i (x i)) * ∏ i, g i (x i)
    ∂Measure.pi (fun _ : Fin d => unitLaw)) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod fun i x => f i x * g i x

theorem tensor_orth {ι : Type*} (f : ι → C(ℝ,ℝ))
    (h : Orthonormal ℝ (fun i => rep (f i))) :
    Orthonormal ℝ (fun x : Fin d → ι => tensor (fun i => f (x i))) := by
  classical
  refine orthonormal_iff_ite.mpr fun x y => ?_
  rw [tensor_inner]
  split
  · subst y
    exact Finset.prod_eq_one fun i _ => (orthonormal_iff_ite.mp h (x i) (x i)).trans (if_pos rfl)
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h.inner_eq_zero hi)

def brs (o : BRS.Order κ d) [NeZero κ] : BRS.Dictionary κ d (CubeL2 d) where
  order := o
  f x := tensor fun i => ψ κ (x i)
  orth := tensor_orth _ (ψ_orth _)

end AHT.Common.Spline
