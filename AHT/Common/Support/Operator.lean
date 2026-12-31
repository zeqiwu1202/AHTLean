import AHT.Common.Support.Chart
import AHT.Common.Support.Coupling
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Conditional expectation between the two cube L² spaces. Composition
with the marginal maps is isometric, so the operator is contractive. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump ContinuousLinearMap
open scoped RealInnerProductSpace
namespace AHT.Common.Support

abbrev CubeL2 (d : ℕ) := Lp ℝ 2 (uniformCube d)
variable {d k : ℕ} {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {x : Z → Point k} {w : Z → Point d}

def operator (hx : MeasurePreserving x ρ (uniformCube k))
    (hw : MeasurePreserving w ρ (uniformCube d)) : CubeL2 k →L[ℝ] CubeL2 d :=
  (adjoint (Lp.compMeasurePreservingₗᵢ ℝ w hw).toContinuousLinearMap).comp
    (Lp.compMeasurePreservingₗᵢ ℝ x hx).toContinuousLinearMap

namespace operator
variable (hx : MeasurePreserving x ρ (uniformCube k)) (hw : MeasurePreserving w ρ (uniformCube d))

theorem contraction : ‖operator hx hw‖ ≤ 1 := by
  unfold operator
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_one₀ (LinearIsometry.norm_toContinuousLinearMap_le _)
    (norm_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)

theorem joint (f : CubeL2 k) (g : CubeL2 d) :
    ⟪operator hx hw f,g⟫ = ∫ z, f (x z) * g (w z) ∂ρ := by
  rw [operator,comp_apply,adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f hx,Lp.coeFn_compMeasurePreserving g hw]
    with z hz hy
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) hz hy

include hx hw in
theorem integrable (f : CubeL2 k) (g : CubeL2 d) :
    Integrable (fun z => f (x z) * g (w z)) ρ :=
  ((Lp.memLp f).comp_measurePreserving hx).integrable_mul
    ((Lp.memLp g).comp_measurePreserving hw)

end operator
end AHT.Common.Support
