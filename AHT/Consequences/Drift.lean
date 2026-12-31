import AHT.Consequences.Gateaux
import AHT.Consequences.Compression
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Conditional drift decomposition and the constant-density special case -/

namespace AHT.Consequences.Drift
noncomputable section

open MeasureTheory Filter Topology

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ] {B : ℝ}
    (F : D.ConditionalDensity μ B) (h : H) (Δ : Lp ℝ 2 (μ.map D.x))

abbrev infoX (D : Design H X W Z) := MeasurableSpace.comap D.x ‹MeasurableSpace X›

def firstInput := (Δ ∘ D.x) * μ[atSolution F h | infoX D]
def secondInput := (Δ ∘ D.x) * (atSolution F h - μ[atSolution F h | infoX D])

theorem at_mem : MemLp (atSolution F h) 2 μ := by
  have hm : Measurable (atSolution F h) :=
    F.measurable.comp (D.x_meas.prodMk (D.w_meas.prodMk ((D.eval_meas h).comp D.x_meas)))
  exact memLp_of_bounded (.of_forall fun z => F.bounds (D.x z) (D.w z) (D.eval h (D.x z)))
    hm.aestronglyMeasurable _

omit [IsProbabilityMeasure μ] in
theorem product_mem : MemLp ((Δ ∘ D.x) * atSolution F h) 2 μ :=
  (Lp.memLp (lift F h Δ 0)).ae_eq (lift_zero F h Δ)

theorem pullout :
    μ[(Δ ∘ D.x) * atSolution F h | infoX D] =ᵐ[μ] firstInput F h Δ :=
  condExp_mul_of_stronglyMeasurable_left
    ((Lp.stronglyMeasurable Δ).comp_measurable (Measurable.of_comap_le le_rfl))
    ((product_mem F h Δ).integrable (by norm_num))
    ((at_mem F h).integrable (by norm_num))

theorem first_mem : MemLp (firstInput F h Δ) 2 μ :=
  ((product_mem F h Δ).condExp (m := infoX D)).ae_eq (pullout F h Δ)

omit [IsProbabilityMeasure μ] in
theorem split_inputs :
    (Δ ∘ D.x) * atSolution F h - firstInput F h Δ = secondInput F h Δ := by
  rw [firstInput,secondInput,mul_sub]

theorem second_mem : MemLp (secondInput F h Δ) 2 μ := by
  rw [← split_inputs]
  exact (product_mem F h Δ).sub (first_mem F h Δ)

theorem centered : μ[secondInput F h Δ | infoX D] =ᵐ[μ] 0 := by
  rw [← split_inputs]
  refine (condExp_sub ((product_mem F h Δ).integrable (by norm_num))
    ((first_mem F h Δ).integrable (by norm_num)) (infoX D)).trans ?_
  refine (EventuallyEq.sub (pullout F h Δ) ?_).trans (by rw [sub_self])
  exact (condExp_congr_ae (pullout F h Δ).symm).trans
    ((condExp_condExp_of_le le_rfl D.x_meas.comap_le).trans (pullout F h Δ))

theorem decomposition (hc : Regular F h) :
    ⇑(deriv (fun t : ℝ => (line D h Δ).moment μ t) 0) =ᵐ[μ]
      μ[firstInput F h Δ | D.info] + μ[secondInput F h Δ | D.info] := by
  rw [(gateaux F h Δ hc).deriv]
  refine (drift_ae F h Δ).trans ?_
  refine EventuallyEq.trans ?_ (condExp_add ((first_mem F h Δ).integrable (by norm_num))
    ((second_mem F h Δ).integrable (by norm_num)) D.info)
  rw [← split_inputs,add_sub_cancel]

theorem homogeneous (hc : Regular F h) {c : ℝ}
    (he : atSolution F h =ᵐ[μ] fun _ => c) :
    ⇑(deriv (fun t : ℝ => (line D h Δ).moment μ t) 0) =ᵐ[μ]
      c • μ[Δ ∘ D.x | D.info] := by
  rw [(gateaux F h Δ hc).deriv]
  refine (drift_ae F h Δ).trans (EventuallyEq.trans ?_ (condExp_smul c _ _))
  apply condExp_congr_ae
  filter_upwards [he] with z hz
  rw [Pi.mul_apply,hz,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- The first term is the image of a function in the X marginal space. -/
theorem guided_input :
    ∃ u : Lp ℝ 2 (μ.map D.x), u ∘ D.x =ᵐ[μ] firstInput F h Δ := by
  obtain ⟨g,hg,he⟩ := StronglyMeasurable.exists_eq_measurable_comp (f := D.x)
    (stronglyMeasurable_condExp (μ := μ) (f := (Δ ∘ D.x) * atSolution F h))
  have hi : MemLp g 2 (μ.map D.x) := by
    rw [memLp_map_measure_iff hg.aestronglyMeasurable D.x_meas.aemeasurable,← he]
    exact (product_mem F h Δ).condExp
  have hx : MeasurePreserving D.x μ (μ.map D.x) := ⟨D.x_meas,rfl⟩
  refine ⟨hi.toLp _,?_⟩
  refine EventuallyEq.trans ?_ (pullout F h Δ)
  rw [he]
  exact hx.quasiMeasurePreserving.ae hi.coeFn_toLp

theorem guided_term :
    ∃ u : Lp ℝ 2 (μ.map D.x), u ∘ D.x =ᵐ[μ] firstInput F h Δ ∧
      (conditional ⟨D.x_meas,rfl⟩
        (show MeasurePreserving D.w μ (μ.map D.w) from ⟨D.w_meas,rfl⟩) u) ∘ D.w =ᵐ[μ]
        μ[firstInput F h Δ | D.info] := by
  obtain ⟨u,hu⟩ := guided_input F h Δ
  exact ⟨u,hu,(conditional_ae _ _ _).trans (condExp_congr_ae hu)⟩

end
end AHT.Consequences.Drift
