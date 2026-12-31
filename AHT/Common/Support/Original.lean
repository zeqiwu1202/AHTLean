import AHT.Common.Support.Operator
import AHT.Common.Support.Outside

/-! The operator of an original dyadic law is a contraction on the two
cube spaces. It kills every centered function vanishing on the image
of the region containing all the structural perturbations. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump ContinuousLinearMap
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {d k m : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ s w : ℝ} {H : Baseline Q B τ} {D : Domains U ν}
    {p : ProbabilityMeasure (Model.Obs d X)} {ρ : Measure (Model.Obs d X)}
    {ξ : Measure (Point d)} {S : Iso μ (uniformCube k)} {T : Iso ξ (uniformCube d)}

structure Marginals (ρ : Measure (Model.Obs d X)) (μ : Measure X)
    (ξ : Measure (Point d)) : Prop where
  x : ρ.map (fun z => z.2.1) = μ
  w : ρ.map Prod.fst = ξ

def Off (V : Set (Point k)) (f : CubeL2 k) :=
  (∫ x, f x ∂uniformCube k) = 0 ∧ ∀ᵐ x ∂uniformCube k, x ∈ V → f x = 0

namespace Marginals
variable (h : Marginals ρ μ ξ) (S : Iso μ (uniformCube k)) (T : Iso ξ (uniformCube d))
include h

theorem structural : MeasurePreserving (fun z : Model.Obs d X => S.toFun z.2.1) ρ (uniformCube k) :=
  S.forward.comp (show MeasurePreserving (fun z : Model.Obs d X => z.2.1) ρ μ from
    ⟨measurable_snd.fst,h.x⟩)

theorem instrument : MeasurePreserving (fun z : Model.Obs d X => T.toFun z.1) ρ (uniformCube d) :=
  T.forward.comp (show MeasurePreserving Prod.fst ρ ξ from ⟨measurable_fst,h.w⟩)

def op : CubeL2 k →L[ℝ] CubeL2 d :=
  operator (h.structural S) (h.instrument T)

theorem contraction : ‖h.op S T‖ ≤ 1 :=
  operator.contraction _ _

theorem inner_eq (f : CubeL2 k) (g : CubeL2 d) :
    ⟪h.op S T f,g⟫ = ∫ z, f (S.toFun z.2.1) * g (T.toFun z.1) ∂ρ :=
  operator.joint _ _ f g

theorem integrable (f : CubeL2 k) (g : CubeL2 d) :
    Integrable (fun z => f (S.toFun z.2.1) * g (T.toFun z.1)) ρ :=
  operator.integrable (h.structural S) (h.instrument T) f g

end Marginals

variable [IsProbabilityMeasure μ]

theorem generated_marginals (hp : Generated D H s w p) :
    Marginals p μ (Uniform.law volume D.W) :=
  ⟨hp.x_law,hp.w_law⟩

theorem kill (hp : Generated D H s w p) (S : Iso μ (uniformCube k))
    (T : Iso (Uniform.law volume D.W) (uniformCube d)) {V : Set (Point k)}
    (hV : Set.MapsTo S.toFun Q.region V) {f : CubeL2 k} (hf : Off V f) :
    (generated_marginals hp).op S T f = 0 := by
  apply ext_inner_right ℝ
  intro g
  rw [Marginals.inner_eq,inner_zero_left]
  have hz : ∫ x, f (S.toFun x) ∂μ = 0 := by
    rw [← integral_map S.forward.measurable.aemeasurable (Lp.stronglyMeasurable f).aestronglyMeasurable,
      S.forward.map_eq,hf.1]
  have h := (Lp.stronglyMeasurable f).measurable.comp S.forward.measurable
  have h' := (Lp.stronglyMeasurable g).measurable.comp T.forward.measurable
  refine generated_zero hp h h' hz ?_ ((generated_marginals hp).integrable S T f g)
  filter_upwards [S.forward.quasiMeasurePreserving.ae hf.2] with x hx
  exact fun hv => hx (hV hv)

end AHT.Common.Support
