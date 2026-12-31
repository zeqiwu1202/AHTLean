import AHT.Common.Moment
import AHT.LowerBound.Combined

/-! The final randomization step in Proposition A.1 with the scale ωλ. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound
namespace AHT.Common
variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {ω : ℝ} {K : Replacement Z ω} {D : Design I X W Z} {μ : Measure Z}
  [IsProbabilityMeasure μ]

namespace Replacement
variable (K : Replacement Z ω) (D : Design I X W Z)
    (C : Classes I) (old new : ProbabilityMeasure Z → Prop)

def transfer
    (hc : ∀ p : D.admissible C old, Compatible D K (p.val : Measure Z))
    (closed : ∀ p : D.admissible C old, new ⟨K.law (p.val : Measure Z),inferInstance⟩) :
    Transfer K.channel (D.problem C old) (D.problem C new) ω where
  map p := ⟨⟨K.law (p.val : Measure Z),inferInstance⟩,closed p,by
    change (C.identified (D.moment (K.law (p.val : Measure Z)))).Nonempty
    rw [(hc p).identified]
    exact p.property.2⟩
  pos := K.weight.1
  law _ := rfl
  null p hp := by
    change C.isNull (D.moment (K.law (p.val : Measure Z)))
    rw [Classes.isNull,(hc p).identified]
    exact hp
  distance p := ((hc p).separation C).symm.le

end Replacement

section
variable {d : ℕ} {B τ r s w α : ℝ} {μX : Measure X} [IsProbabilityMeasure μX]
    (R : LowerBound.Replacement B τ r) (K : Replacement (Model.Obs d X) ω)
    (C : Classes (Candidates X B)) (old new : ProbabilityMeasure (Model.Obs d X) → Prop)

abbrev replaced (p : ProbabilityMeasure (Model.Obs d X)) : ProbabilityMeasure (Model.Obs d X) :=
  ⟨(R.channel d X).law (p : Measure _),inferInstance⟩

def middle (R : LowerBound.Replacement B τ r)
    (old : ProbabilityMeasure (Model.Obs d X) → Prop) (p : ProbabilityMeasure (Model.Obs d X)) :=
  ∃ q, old q ∧ p = replaced R q

theorem preserve_risk {rate : ℕ → ℝ}
    (hc : ∀ p, old p → Compatible (R.model d X) K (replaced R p))
    (closed : ∀ p, old p → new ⟨K.law (replaced R p),inferInstance⟩)
    (h : ((R.model d X).problem C old).randomBound rate α) :
    ((R.model d X).problem C new).lowerBound rate α := by
  have h₁ := (R.transfer C old (middle R old)
    (fun p => ⟨p.val,p.property.1,rfl⟩)).randomBound h
  apply Problem.lowerBound_of_randomBound
  refine (K.transfer (R.model d X) C (middle R old) new ?_ ?_).randomBound h₁
  · rintro ⟨p,⟨q,hq,rfl⟩,_⟩
    exact hc q hq
  · rintro ⟨p,⟨q,hq,rfl⟩,_⟩
    exact closed q hq

theorem finite_lower
    (L : FiniteLevels μX C old τ s w) (ca : CaiLow)
    (hs : 0 ≤ s) (hw : 0 < w) (hα : α < 1)
    (hc : ∀ p, old p → Compatible (R.model d X) K (replaced R p))
    (closed : ∀ p, old p → new ⟨K.law (replaced R p),inferInstance⟩) :
    ((R.model d X).problem C new).lowerBound (lowerRate s w) α :=
  preserve_risk R K C old new hc closed (L.original R.level ca hs hw hα)

theorem dense_lower
    (L : DenseLevels μX C old τ w) (hw : 0 < w) (hα : α < 1)
    (hc : ∀ p, old p → Compatible (R.model d X) K (replaced R p))
    (closed : ∀ p, old p → new ⟨K.law (replaced R p),inferInstance⟩) :
    ((R.model d X).problem C new).lowerBound (denseRate w) α :=
  preserve_risk R K C old new hc closed (L.original R.level hw hα)
end

end AHT.Common
