import AHT.Common.Kernel.Transition
import AHT.Common.Support.Realization

/-! Actual cube couplings for the identity and for a transported operator. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open ContinuousLinearMap
variable {w : ℕ} {c : ℝ} (F : Iso (uniformCube d) (uniformCube w))

def diag (d : ℕ) : Realization (ContinuousLinearMap.id ℝ (CubeL2 d)) where
  law := (uniformCube d).map (fun x => (x,x))
  probability := Measure.isProbabilityMeasure_map (by fun_prop)
  w := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id
  x := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id
  inner f g := by
    rw [id_apply,L2.inner_def,integral_map (f := fun z : Point d × Point d => f z.2 * g z.1) (by fun_prop)
      (((Lp.stronglyMeasurable f).comp_measurable measurable_snd).mul
        ((Lp.stronglyMeasurable g).comp_measurable measurable_fst)).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => Real.inner_apply (f x) (g x))

def push (z : Point d × Point d) := (F.toFun z.1,z.2)

theorem measurable_push : Measurable (push F) :=
  (F.forward.measurable.comp measurable_fst).prodMk measurable_snd

def transported {P : CubeL2 d →L[ℝ] CubeL2 d} (Q : Realization P) :
    Realization ((lift F).toContinuousLinearMap.comp P) where
  law := Q.law.map (push F)
  probability := Measure.isProbabilityMeasure_map (measurable_push F).aemeasurable
  w := by
    rw [Measure.map_map measurable_fst (measurable_push _)]
    change Q.law.map (F.toFun ∘ Prod.fst) = _
    rw [← Measure.map_map F.forward.measurable measurable_fst,Q.w,F.forward.map_eq]
  x := by
    rw [Measure.map_map measurable_snd (measurable_push _)]
    exact Q.x
  inner f g := by
    change ⟪lift F (P f),g⟫ = _
    rw [lift_inner,Q.inner,integral_map (f := fun z => f z.2 * g z.1) (measurable_push F).aemeasurable
      (((Lp.stronglyMeasurable f).comp_measurable measurable_snd).mul
        ((Lp.stronglyMeasurable g).comp_measurable measurable_fst)).aestronglyMeasurable]
    apply integral_congr_ae
    have hm : MeasurePreserving Prod.fst Q.law (uniformCube d) := ⟨measurable_fst,Q.w⟩
    filter_upwards [hm.quasiMeasurePreserving.ae (lift_ae F.symm g)] with z hz
    exact congrArg (f z.2 * ·) hz

end AHT.Common.Kernel
