import AHT.Common.Support.Design
import AHT.Common.Geometry.Blend

/-! The blended operator is exactly the conditional expectation for the
transformed law. The independent outcome replacements do not contribute
to the cross Gram matrix. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {d k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ξ : Measure (Point d)} {B τ ω C b L : ℝ} (N : Mixing B τ C b L ω)
    {p q : ProbabilityMeasure (Model.Obs d X)} {π : Measure (Point d × X)}
    [IsProbabilityMeasure π] {ρ : Measure (Point d × Point k)}
    (S : Iso μ (uniformCube k)) (T : Iso ξ (uniformCube d))

theorem transformed_joint :
    (Fresh.transform N.R π N.weight p : Measure (Model.Obs d X)).map joint =
      ENNReal.ofReal ω • (p : Measure (Model.Obs d X)).map joint + ENNReal.ofReal (1-ω) • π := by
  change ((Fresh.channel N.R π N.weight).law (replaced N.R p)).map joint = _
  rw [Replacement.mixture,Measure.map_add _ _ joint_meas,Measure.map_smul,Measure.map_smul,
    Fresh.joint_law]
  have he : (replaced N.R p : Measure (Model.Obs d X)).map joint =
      (p : Measure (Model.Obs d X)).map joint := N.R.invariant _ joint_meas (fun _ _ => rfl)
  rw [he]

theorem Marginals.transform (h : Marginals p μ ξ) (hw : π.map Prod.fst = ξ)
    (hx : π.map Prod.snd = μ) : Marginals (Fresh.transform N.R π N.weight p) μ ξ :=
  ⟨(Fresh.same_x N.R π N.weight p (hx.trans h.x.symm)).trans h.x,
   (Fresh.same_w N.R π N.weight p (hw.trans h.w.symm)).trans h.w⟩

variable [IsProbabilityMeasure ρ] (hW : ρ.map Prod.fst = uniformCube d)
    (hX : ρ.map Prod.snd = uniformCube k) {A : CubeL2 k →L[ℝ] CubeL2 d}

def Represents (ρ : Measure (Point d × Point k)) (A : CubeL2 k →L[ℝ] CubeL2 d) :=
  ∀ f g, ⟪A f,g⟫ = ∫ z, f z.2 * g z.1 ∂ρ

theorem blended (h : Marginals p μ ξ) (ha : Represents ρ A) :
    (h.transform N (T.fst S hW) (T.snd S hX)).op S T =
      Geometry.blend ω A (h.op S T) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  let u (z : Point d × Point k) := f z.2 * g z.1
  let v := u ∘ Prod.map T.toFun S.toFun
  have hu : Measurable u := ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
  have hv : Measurable v := hu.comp (T.forward.measurable.prodMap S.forward.measurable)
  have hi : Integrable v ((p : Measure (Model.Obs d X)).map joint) :=
    (integrable_map_measure hv.aestronglyMeasurable joint_meas.aemeasurable).mpr
      (h.integrable S T f g)
  have ht := T.joint S hW hX
  have hj : Integrable v (T.coupling S ρ) :=
    ht.integrable_comp_of_integrable (show Integrable u ρ from
      operator.integrable ⟨measurable_snd,hX⟩ ⟨measurable_fst,hW⟩ f g)
  rw [Marginals.inner_eq,Geometry.blend,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,ha f g,Marginals.inner_eq]
  change (∫ z, v (joint z) ∂(Fresh.transform N.R (T.coupling S ρ) N.weight p :
    Measure (Model.Obs d X))) = (1-ω)*(∫ z, u z ∂ρ) + ω*∫ z, v (joint z) ∂(p : Measure _)
  rw [← integral_map joint_meas.aemeasurable hv.aestronglyMeasurable,transformed_joint,
    integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
      (hj.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal N.weight.1.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr N.weight.2.le),
    integral_map joint_meas.aemeasurable hv.aestronglyMeasurable,
    smul_eq_mul,smul_eq_mul,add_comm]
  have he : (∫ z, v z ∂T.coupling S ρ) = ∫ z, u z ∂ρ :=
    (integral_map ht.measurable.aemeasurable hu.aestronglyMeasurable).symm.trans
      (by rw [ht.map_eq])
  rw [he]

end AHT.Common.Support
