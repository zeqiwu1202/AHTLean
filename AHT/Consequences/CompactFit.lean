import AHT.Power.MeasurableSelection
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurable restricted fit on a compact metric parameter space

The criterion is required to be continuous in the parameter and
measurable at each fixed parameter. No uniqueness condition is needed.
-/

namespace AHT.Consequences
noncomputable section
open MeasureTheory TopologicalSpace Filter Set

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_from_dist {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (f : Ω → Y)
    (h : ∀ y, Measurable (fun ω => dist (f ω) y)) : Measurable f := by
  apply measurable_of_isOpen
  intro s hs
  choose ε hε he using fun y : s => Metric.isOpen_iff.mp hs y.1 y.2
  let U (y : s) := Metric.ball y.val (ε y)
  have hU : s = ⋃ y, U y := by
    refine Set.Subset.antisymm (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩)
      (iUnion_subset he)
    exact Metric.mem_ball_self (hε _)
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable U
    (fun _ => Metric.isOpen_ball)
  rw [hU,← hcov,preimage_iUnion₂]
  exact MeasurableSet.biUnion hT fun y _ => measurableSet_lt (h _) measurable_const

variable {H : Type*} [MetricSpace H] [CompactSpace H] [Nonempty H]

theorem measurable_criterion [MeasurableSpace C(H,ℝ)] [BorelSpace C(H,ℝ)]
    (f : Ω → C(H,ℝ)) (hm : ∀ x, Measurable (fun ω => f ω x)) : Measurable f := by
  let u := denseSeq H
  have hu : DenseRange u := denseRange_denseSeq H
  apply measurable_from_dist
  intro g
  have he (ω : Ω) : dist (f ω) g = ⨆ i, dist (f ω (u i)) (g (u i)) := by
    have hb : BddAbove (Set.range (fun i => dist (f ω (u i)) (g (u i)))) :=
      ⟨dist (f ω) g,by rintro _ ⟨i,rfl⟩; exact ContinuousMap.dist_apply_le_dist (u i)⟩
    refine le_antisymm ?_ (ciSup_le fun i => ContinuousMap.dist_apply_le_dist (u i))
    rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro x
    exact hu.induction_on (p := fun y => dist (f ω y) (g y) ≤
      ⨆ i, dist (f ω (u i)) (g (u i))) x
      (isClosed_le ((f ω).continuous.dist g.continuous) continuous_const) (fun i => le_ciSup hb i)
  simp_rw [he]
  exact Measurable.iSup fun i => (hm _).dist measurable_const

variable [MeasurableSpace H] [BorelSpace H]

theorem compact_fit (loss : Ω → H → ℝ) (hc : ∀ ω, Continuous (loss ω))
    (hm : ∀ h, Measurable (fun ω => loss ω h)) :
    ∃ h : Ω → H, Measurable h ∧ ∀ ω x, loss ω (h ω) ≤ loss ω x := by
  letI : MeasurableSpace C(H,ℝ) := borel _
  letI : BorelSpace C(H,ℝ) := ⟨rfl⟩
  let P := fun (g : C(H,ℝ)) (h : H) => ∀ x, g h ≤ g x
  have hs : IsClosed {p : C(H,ℝ) × H | P p.1 p.2} := by
    unfold P
    rw [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_eval
      (continuous_fst.eval continuous_const)
  have hex (g : C(H,ℝ)) : ∃ h, P g h := by
    obtain ⟨h,_,hh⟩ := isCompact_univ.exists_isMinOn univ_nonempty g.continuous.continuousOn
    exact ⟨h,fun x => hh (mem_univ x)⟩
  obtain ⟨pick,hp,hspec⟩ := Power.ClosedChoice.exists_measurable P hs hex
  let f := fun ω => (⟨loss ω,hc ω⟩ : C(H,ℝ))
  exact ⟨pick ∘ f,hp.comp (measurable_criterion f hm),fun ω => hspec (f ω)⟩

end
end AHT.Consequences
