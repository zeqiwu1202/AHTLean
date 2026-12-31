import AHT.Common.Pairing.Span
import AHT.Common.Pairing.JointLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional means given the root permutation. Under the iid tree law
the conditional distribution of the children is their product law. -/
namespace AHT.Common.Pairing.Tree.Recurrence
noncomputable section
open MeasureTheory Joint

variable {ι A E : Type} [Fintype ι] [MeasurableSpace A] [Fintype A] [Nonempty A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Z : Tree ι A → E} (R : Recurrence Z)

theorem root_mean (hi : Integrable Z (iidTree ι A)) (hz : ∫ t, Z t ∂iidTree ι A = 0)
    (a : A) :
    Integrable (fun u => Z (node a u)) (Measure.pi fun _ : ι => iidTree ι A) ∧
    (∫ u, Z (node a u) ∂(Measure.pi fun _ : ι => iidTree ι A)) = R.offset a := by
  let μ := Measure.pi fun _ : ι => iidTree ι A
  have hi' (i : ι) : Integrable (fun u : ι → Tree ι A => Z (u i)) μ :=
    (measurePreserving_eval (fun _ : ι => iidTree ι A) i).integrable_comp_of_integrable hi
  have hj (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun u : ι → Tree ι A => R.part a i (Z (u i))) μ :=
    (R.part a i).toContinuousLinearMap.integrable_comp (hi' i)
  simp_rw [R.eqn]
  have hh := integrable_finsetSum _ hj
  refine ⟨(integrable_const _).add hh,?_⟩
  rw [integral_add (integrable_const _) hh,integral_finsetSum _ hj]
  have he (i : ι) : ∫ u : ι → Tree ι A, R.part a i (Z (u i)) ∂μ = 0 := by
    have hp := measurePreserving_eval (fun _ : ι => iidTree ι A) i
    change ∫ u : ι → Tree ι A, (R.part a i).toContinuousLinearMap (Z (u i)) ∂μ = 0
    rw [(R.part a i).toContinuousLinearMap.integral_comp_comm (hi' i)]
    have hu : (∫ u : ι → Tree ι A, Z (u i) ∂μ) = 0 := by
      rw [← integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable),
        hp.map_eq,hz]
    rw [hu,map_zero]
  simp [he,μ]

theorem root_span (hi : Integrable Z (iidTree ι A)) (hz : ∫ t, Z t ∂iidTree ι A = 0)
    (hs : spanDiff R.offset = ⊤) : spanDiff Z = ⊤ := by
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩,rfl⟩
  obtain ⟨ha,hea⟩ := R.root_mean hi hz a
  obtain ⟨hb,heb⟩ := R.root_mean hi hz b
  let S := spanDiff Z
  haveI : IsClosed (S : Set E) := S.closed_of_finiteDimensional
  change R.offset a - R.offset b ∈ S
  rw [← hea,← heb,← integral_sub ha hb,← Submodule.Quotient.mk_eq_zero]
  change S.mkQ.toContinuousLinearMap _ = 0
  erw [← S.mkQ.toContinuousLinearMap.integral_comp_comm (ha.sub hb)]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  exact Submodule.Quotient.mk_eq_zero S |>.mpr (sub_mem_spanDiff Z _ _)

end
end AHT.Common.Pairing.Tree.Recurrence
