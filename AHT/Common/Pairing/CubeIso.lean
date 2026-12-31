import AHT.Common.Pairing.Decode
import AHT.Common.Pairing.CrossMoment

/-! # A single permutation tree gives an almost-everywhere bijection of cubes -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.LowerBound.Bump Address Function Filter

variable {d q : ℕ} {ι : Type} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]

include hq in
theorem coding_preserving : MeasurePreserving (coding e) (law ι) (uniformCube d) := by
  have hm := (continuous_coding e hq).measurable
  refine ⟨hm,?_⟩
  rw [← (decode_preserving e hq).map_eq,Measure.map_map hm (measurable_decode e hq)]
  exact (Measure.map_congr (show coding e ∘ decode e hq =ᵐ[uniformCube d] id
    from coding_decode e hq)).trans Measure.map_id

theorem decode_coding : ∀ᵐ x ∂law ι, decode e hq (coding e x) = x := by
  have hm : MeasurableSet {x | decode e hq (coding e x) = x} :=
    measurableSet_eq_fun ((measurable_decode e hq).comp (continuous_coding e hq).measurable)
      measurable_id
  rw [← (decode_preserving e hq).map_eq,ae_map_iff (measurable_decode e hq).aemeasurable hm]
  filter_upwards [coding_decode e hq] with x hx
  rw [hx]

def addressIso : Iso (uniformCube d) (law ι) :=
  ⟨decode e hq,coding e,decode_preserving e hq,coding_preserving e hq,
    coding_decode e hq,decode_coding e hq⟩

variable [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

def routeIso (t : PermTree ι) : Iso (law ι) (law ι) where
  toFun := route t
  invFun := undo t
  forward := preserving t
  backward := by
    have hc := continuous_route_fixed t
    have hu : Continuous (undo t) :=
      ((routing t).toHomeomorphOfContinuousClosed hc hc.isClosedMap).continuous_invFun
    refine ⟨hu.measurable,?_⟩
    conv_lhs => rw [← (preserving t).map_eq]
    rw [Measure.map_map hu.measurable hc.measurable,
      show undo t ∘ route t = id from funext (undo_route t),Measure.map_id]
  left := Eventually.of_forall (undo_route t)
  right := Eventually.of_forall (route_undo t)

variable {d' r : ℕ} (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)

def pairing (t : PermTree ι) : Iso (uniformCube d) (uniformCube d') :=
  ((addressIso e hq).trans (routeIso t)).trans (addressIso g hr).symm

theorem pairing_apply (t : PermTree ι) (x : Point d) :
    (pairing e hq g hr t).toFun x = coding g (route t (decode e hq x)) := rfl

theorem pairing_coded (t : PermTree ι) :
    ∀ᵐ x ∂law ι, (pairing e hq g hr t).toFun (coding e x) = coding g (route t x) := by
  filter_upwards [decode_coding e hq] with x hx
  rw [pairing_apply,hx]

/-- Transfer of the bilinear form to the common address space. The
structural input may be merely measurable, as for ring averages. -/
theorem pairing_integral (t : PermTree ι) {f : Point d → ℝ} {h : Point d' → ℝ}
    (hf : Measurable f) (hh : Measurable h) :
    (∫ x, h ((pairing e hq g hr t).toFun x) * f x ∂uniformCube d) =
      ∫ x, h (coding g (route t x)) * f (coding e x) ∂law ι := by
  have hm : Measurable (fun x => h ((pairing e hq g hr t).toFun x) * f x) :=
    (hh.comp (pairing e hq g hr t).forward.measurable).mul hf
  let k := fun x => h ((pairing e hq g hr t).toFun x) * f x
  change (∫ x, k x ∂uniformCube d) = _
  rw [← (coding_preserving e hq).map_eq]
  unfold k
  rw [integral_map
    (continuous_coding e hq).aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae ((pairing_coded e hq g hr t).mono fun x hx => by dsimp only; rw [hx])

theorem continuous_basis {κ : ℕ} (a : Index (Fin d) κ) :
    Continuous (fun x => basis x a) := by
  unfold basis
  exact (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _)).sub continuous_const

theorem moment_integral {κ κ' : ℕ} (t : PermTree ι)
    (a : Index (Fin d') κ') (b : Index (Fin d) κ) :
    moment e g t a b =
      ∫ x, basis ((pairing e hq g hr t).toFun x) a * basis x b ∂uniformCube d :=
  (pairing_integral e hq g hr t (continuous_basis b).measurable
    (continuous_basis a).measurable).symm

end
end AHT.Common.Pairing.Grid
