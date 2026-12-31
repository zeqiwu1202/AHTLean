import AHT.Power.MeasurableFitSieves
import AHT.Main.ConditionalMoment

/-! # Theorem 3.2 using the constructed measurable fit -/

noncomputable section
open MeasureTheory Filter

namespace AHT.NPQIV

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
    {G : RES.Family S (fun p => (law p : Measure Z))} {A : Rule S D}
    {R : Coordinates A G} {H : Classes I} {T : ℕ → Set I} {s : Smoothness}
    {α b C : ℝ}

namespace Rule.FitConditions

variable (a : A.FitConditions (restricted S T))

theorem minimizer : Minimizer a.rule T :=
  ⟨a.feasible, Eventually.of_forall a.optimal⟩

theorem inputs (h : Sieves R H T s) (ext : Inputs h b) : Inputs (a.sieves h) b :=
  ⟨ext.power,ext.process,ext.tails,ext.dobler⟩

end Rule.FitConditions

/-- No selected minimizer or measurability of the final rejection event
is assumed. Only observable matrices and the original sieve conditions
are used for both sides of the risk. -/
theorem measurable_conditional_moment_power [Nonempty X] (h : Sieves R H T s)
    (ext : Inputs h b) (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (hg : A.GramMeasurable)
    (hm : ∀ n i, Measurable fun z => A.singular n z i) :
    Guarantees D H law s ((h.fitConditions hs.nonempty hg hm).isTest α) := by
  let a := h.fitConditions hs.nonempty hg hm
  exact conditional_moment_power (a.sieves h) (a.inputs h ext) hs ha ha' (a.isTest α) a.minimizer

end AHT.NPQIV
