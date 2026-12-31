import AHT.Main.Lower
import AHT.Core.Quantile

/-! Passing a minimax lower bound from a subfamily to a larger class
keeps the same separation constants. Both problems retain the requirement
of a nonempty identified set. -/
noncomputable section
open MeasureTheory Filter
namespace AHT.Common.Support

variable {X W I Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design I X W Z} {K : Classes I} {p q : ProbabilityMeasure Z → Prop}
    {rate : ℕ → ℝ} {α : ℝ}

theorem enlarge (h : ∀ P, p P → q P) (hp : (D.problem K p).lowerBound rate α) :
    (D.problem K q).lowerBound rate α := by
  let P := D.problem K p
  let Q := D.problem K q
  let e (a : D.admissible K p) : D.admissible K q :=
    ⟨a.val,h a.val a.property.1,a.property.2⟩
  have hr (n : ℕ) (δ : ℝ) (T : Test (Fin n → Z)) : P.risk T δ ≤ Q.risk T δ :=
    add_le_add (P.size_le T (Q.size_nonneg T)
      (fun a ha => Q.le_size T (p := e a) ha))
      (P.miss_le T (Q.miss_nonneg T δ) (fun a ha => Q.le_miss T (p := e a) ha))
  have hm (n : ℕ) (δ : ℝ) : P.minimax n δ ≤ Q.minimax n δ := by
    apply le_ciInf
    intro T
    refine le_trans ?_ (hr n δ T.val)
    exact ciInf_le (f := fun U : {T : Test (Fin n → Z) // T.binary} => P.risk U.val δ)
      ⟨0,by rintro _ ⟨t,rfl⟩; exact P.risk_nonneg _ _⟩ T
  obtain ⟨c,hc,hl⟩ := hp
  refine ⟨c,hc,hl.trans_le (liminf_le_liminf (.of_forall fun n => hm n _) ?_ ?_)⟩
  · exact isBoundedUnder_of_eventually_ge (.of_forall fun n =>
      (P.randomized_nonneg n _).trans (P.randomized_le_minimax n _))
  exact isCoboundedUnder_ge_of_le atTop fun n => Q.minimax_le n _

end AHT.Common.Support
