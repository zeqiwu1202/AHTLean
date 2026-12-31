import AHT.Common.Support.Dictionary
import AHT.Raw.Primitives

/-! On the observed support the population Gram matrix is the identity.
The cross matrix is the finite-dimensional compression of conditional
expectation between cube spaces. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound.Bump AHT.Common.BRS
open AHT.Covariance AHT.Spectral ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {X W Z : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableEq X] [MeasurableEq W]
    {μ : Measure X} {ξ : Measure W} {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {D : Dictionary κ d (CubeL2 d)} {E : Dictionary θ k (CubeL2 k)} {M N : ℝ}
    (R : Representatives D M) (F : Representatives E N)
    (S : Iso μ (uniformCube d)) (T : Iso ξ (uniformCube k))
    {x : Z → X} {w : Z → W} (hx : MeasurePreserving x ρ μ) (hw : MeasurePreserving w ρ ξ)

namespace Representatives

theorem compression (j l : ℕ) :
    cross ρ (R.basis S j ∘ x) (F.basis T l ∘ w) =
      Geometry.compress (D.frame j) (E.frame l)
        (operator (S.forward.comp hx) (T.forward.comp hw)) := by
  have hi : Integrable (observation (R.basis S j ∘ x) (F.basis T l ∘ w)) ρ := by
    have hm := outer_meas ((R.measurable S j).comp hx.measurable).stronglyMeasurable
      ((F.measurable T l).comp hw.measurable).stronglyMeasurable
    refine Integrable.of_bound hm.aestronglyMeasurable (M*j + N*l) (.of_forall fun z => ?_)
    rw [observation,norm_rankOne,Function.comp_apply,Function.comp_apply]
    nlinarith [R.envelope S j (x z),F.envelope T l (w z),
      sq_nonneg (‖F.basis T l (w z)‖ - ‖R.basis S j (x z)‖)]
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro b
  rw [Geometry.compress,comp_apply,comp_apply,analysisMap,adjoint_inner_left,operator.joint,
    real_inner_comm b,cross,ContinuousLinearMap.integral_apply hi,
    ← integral_inner (hi.apply_continuousLinearMap a)]
  apply integral_congr_ae
  filter_upwards [hx.quasiMeasurePreserving.ae (R.evaluation S a),
    hw.quasiMeasurePreserving.ae (F.evaluation T b)] with z hz hy
  rw [observation,rankOne_apply,real_inner_smul_right,real_inner_comm _ b]
  exact congrArg₂ (· * ·) hz hy

include hx

theorem gram (j : ℕ) :
    cross ρ (R.basis S j ∘ x) (R.basis S j ∘ x) = 1 := by
  rw [R.compression R S S hx hx]
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro b
  rw [Geometry.compress,comp_apply,comp_apply,analysisMap,adjoint_inner_left,operator,
    comp_apply,adjoint_inner_left,one_apply]
  exact ((Lp.compMeasurePreservingₗᵢ ℝ _ (S.forward.comp hx)).inner_map_map _ _).trans
    ((D.frame j).inner_map_map _ _)

theorem positive (j : ℕ) : Raw.Positive ρ (R.basis S j ∘ x) := by
  constructor
  · rw [R.gram S hx]
    exact isPositive_one
  · rw [R.gram S hx]
    exact Function.injective_id

end Representatives

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E →L[ℝ] E}

theorem root_id (h : G.IsPositive) (he : G = 1) : (Raw.rootOf h).P = 1 :=
  AHT.Power.MatrixOps.root_unique isPositive_one (by rw [he]; rfl)

theorem inv_id (h : G.IsPositive) (he : G = 1) : (Raw.rootOf h).N = 1 := by
  rw [Raw.Root.N,root_id h he,Ring.inverse_one]

variable {f : Z → E}

omit [IsProbabilityMeasure ρ] in
theorem white_id (p : Raw.Positive ρ f) (he : cross ρ f f = 1) : p.standard.white = f := by
  funext z
  exact DFunLike.congr_fun (inv_id p.pos he) _

end
end AHT.Common.Support
