import AHT.Common.Kernel.OnRings

/-! The infinite attenuation series restricts to a single term on each
piece of the partition. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open Geometry ContinuousLinearMap
variable {b : ℕ} {D : Damping (CubeL2 d)} {θ : ℝ}

def pieceCut (d u j : ℕ) := cut (uniformCube d) (ringSet d u j)

namespace OnRings
variable (h : OnRings D u b θ)
include h

theorem zero_cut (he : b+i ≠ j) :
    pieceCut d u j (D.φ i) = 0 := by
  apply Lp.ext
  have hh : ⇑(D.φ i) =ᵐ[piece d u j] (0 : Point d → ℝ) := h.vanishes he
  exact (cut_ae _).trans (hh.trans (Lp.coeFn_zero _ _ _).symm)

theorem restrict_sum (f : CubeL2 d) (j : ℕ) :
    pieceCut d u j (f-D.op f) =
      ((1-D.r (j-b)) * ⟪vector D b j,f⟫) • pieceCut d u j (vector D b j) := by
  change pieceCut d u j (f-D.applyD f) = _
  rw [Damping.applyD,sub_sub_cancel,(pieceCut d u j).map_tsum (D.series f)]
  by_cases hj : b ≤ j
  · rw [tsum_eq_single (j-b),map_smul,vector,if_pos hj,Damping.coeff]
    intro i hi
    rw [map_smul,h.zero_cut (by omega : b+i ≠ j),smul_zero]
  · rw [vector,if_neg hj,map_zero,smul_zero]
    refine Eq.trans (tsum_congr (g := fun _ => (0 : Lp ℝ 2 (piece d u j))) ?_) tsum_zero
    intro i
    rw [map_smul,h.zero_cut (by omega : b+i ≠ j),smul_zero]

end OnRings

def perturbed (D : Damping (CubeL2 d)) (u : ℕ) (θ : ℝ) :=
  (averages d u).starProjection - θ • (ContinuousLinearMap.id ℝ (CubeL2 d) - D.op)

namespace OnRings
variable (h : OnRings D u b θ)
include h

theorem piece_formula (f : CubeL2 d) (j : ℕ) :
    ∀ᵐ x ∂piece d u j, perturbed D u θ f x =
      ((piece d u j).real univ)⁻¹ * (∫ y, f y ∂piece d u j) -
        (weight D b j θ * ∫ y, vector D b j y * f y ∂piece d u j) * vector D b j x := by
  have he : ⇑(f-D.op f) =ᵐ[piece d u j] (fun x =>
      ((1-D.r (j-b))*⟪vector D b j,f⟫) * vector D b j x) := by
    refine (cut_ae _).symm.trans ?_
    change ⇑(pieceCut d u j (f-D.op f)) =ᵐ[piece d u j] _
    rw [h.restrict_sum]
    apply (Lp.coeFn_smul _ _).trans
    filter_upwards [cut_ae (s := ringSet d u j) (vector D b j)] with x hx
    exact congrArg (_ * ·) hx
  rw [h.vector_inner]
  have hm : (piece d u j).real univ = (uniformCube d).real (ringSet d u j) :=
    measureReal_restrict_apply_univ _
  rw [hm,perturbed,sub_apply,smul_apply,sub_apply,id_apply]
  filter_upwards [average_on u j f, he,
    ae_restrict_of_ae (Lp.coeFn_sub ((averages d u).starProjection f) (θ • (f-D.op f))),
    ae_restrict_of_ae (Lp.coeFn_smul θ (f-D.op f))] with x hx hy hl hr
  rw [hl,Pi.sub_apply,hr,Pi.smul_apply,hx,hy,smul_eq_mul,weight]
  simp only [piece,mul_assoc]

end OnRings
end AHT.Common.Kernel
