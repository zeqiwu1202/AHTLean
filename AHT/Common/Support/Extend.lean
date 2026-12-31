import AHT.Common.Support.Iso

/-! Give an exact prescribed isomorphism on one patch, and fill the
complement by the atomless construction. The exceptional set on which
the inverse identity fails is measurable and null. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical
namespace AHT.Common.Support.Iso

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {U : Set X} {V : Set Y}
    (hu : MeasurableSet U) (hv : MeasurableSet V)
    (A : Iso (μ.restrict U) (ν.restrict V))
    (B : Iso (μ.restrict Uᶜ) (ν.restrict Vᶜ))
include hu hv

theorem glued_forward :
    MeasurePreserving (U.piecewise A.toFun B.toFun) μ ν := by
  have hm : Measurable (U.piecewise A.toFun B.toFun) := A.forward.measurable.piecewise hu B.forward.measurable
  have ha : U.piecewise A.toFun B.toFun =ᵐ[μ.restrict U] A.toFun :=
    (ae_restrict_mem hu).mono fun _ hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hb : U.piecewise A.toFun B.toFun =ᵐ[μ.restrict Uᶜ] B.toFun :=
    (ae_restrict_mem hu.compl).mono fun _ hx => Set.piecewise_eq_of_notMem _ _ _ hx
  refine ⟨hm,?_⟩
  refine (congrArg (fun ρ => ρ.map (U.piecewise A.toFun B.toFun))
    (Measure.restrict_add_restrict_compl (μ := μ) hu).symm).trans ?_
  rw [Measure.map_add _ _ hm,
    Measure.map_congr ha,Measure.map_congr hb,A.forward.map_eq,B.forward.map_eq,
    Measure.restrict_add_restrict_compl hv]

theorem glued_left :
    ∀ᵐ x ∂μ, V.piecewise A.invFun B.invFun (U.piecewise A.toFun B.toFun x) = x := by
  apply (show ∀ P : X → Prop, (∀ᵐ x ∂μ.restrict U, P x) ∧ (∀ᵐ x ∂μ.restrict Uᶜ, P x) →
      ∀ᵐ x ∂μ, P x from fun P h => by
      rw [← Measure.restrict_add_restrict_compl (μ := μ) hu,ae_add_measure_iff]
      exact h)
  constructor
  · filter_upwards [ae_restrict_mem hu,A.forward.quasiMeasurePreserving.ae
      (ae_restrict_mem hv),A.left] with x hx hy he
    simp [hx,hy,he]
  filter_upwards [ae_restrict_mem hu.compl,B.forward.quasiMeasurePreserving.ae
    (ae_restrict_mem hv.compl),B.left] with x hx hy he
  simp only [Set.mem_compl_iff] at hx hy
  simp [hx,hy,he]

def glue : Iso μ ν where
  toFun := U.piecewise A.toFun B.toFun
  invFun := V.piecewise A.invFun B.invFun
  forward := glued_forward hu hv A B
  backward := glued_forward hv hu A.symm B.symm
  left := glued_left hu hv A B
  right := glued_left hv hu A.symm B.symm

theorem extend [Nonempty X] [Nonempty Y] {f : X → unitInterval} {g : Y → unitInterval}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    [NoAtoms μ] [NoAtoms ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ T : Iso μ ν, EqOn T.toFun A.toFun U ∧ EqOn T.invFun A.invFun V := by
  have h : μ U = ν V := by
    have he := congrArg (fun ρ : Measure Y => ρ univ) A.forward.map_eq
    simpa only [Measure.map_apply A.forward.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] using he
  have he : μ.restrict Uᶜ univ = ν.restrict Vᶜ univ := by
    rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,
      measure_compl hu (measure_ne_top _ _),measure_compl hv (measure_ne_top _ _),
      measure_univ,measure_univ,h]
  obtain ⟨K⟩ := exists_of_mass _ _ hf hg he
  exact ⟨glue hu hv A K, fun _ hx => Set.piecewise_eq_of_mem _ _ _ hx,
    fun _ hy => Set.piecewise_eq_of_mem _ _ _ hy⟩

omit hu hv
variable (T : Iso μ ν)

def good := {x | T.invFun (T.toFun x) = x}

theorem measurable_good [MeasurableEq X] : MeasurableSet T.good :=
  measurableSet_eq_fun (T.backward.measurable.comp T.forward.measurable) measurable_id

theorem null : μ T.goodᶜ = 0 := ae_iff.mp T.left

def pull (g : Y → ℝ) := T.good.indicator (g ∘ T.toFun)

theorem measurable_pull [MeasurableEq X] {g : Y → ℝ} (hg : Measurable g) : Measurable (T.pull g) :=
  (hg.comp T.forward.measurable).indicator T.measurable_good

theorem pull_ae (g : Y → ℝ) : T.pull g =ᵐ[μ] (g ∘ T.toFun) :=
  T.left.mono fun _ hx => Set.indicator_of_mem (s := T.good) hx _

theorem pull_zero (g : Y → ℝ) {x : X} (hx : x ∉ T.good) : T.pull g x = 0 :=
  Set.indicator_of_notMem hx _

end AHT.Common.Support.Iso
