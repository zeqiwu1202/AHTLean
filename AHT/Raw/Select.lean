import AHT.Raw.Test
import AHT.Geometry.Signal
import AHT.Power.FramePrefix

/-! A single Borel implementation of the guided rule on all samples. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
open AHT.Power.MatrixOps Module

namespace System
variable (U : System S X W)

theorem dim (S : Scan P) (n i : ℕ) :
    finrank ℝ (Space (S.J n i)) ≤ finrank ℝ (Space (S.k n i)) := by
  simpa only [Space,finrank_euclideanSpace_fin] using (S.more n i).le

def choose (D : Design I X W Z) : U.Selection D := fun n i =>
  let d := U.slot D n i
  let ι := includeFirst (U.le n i).le
  { V := fun z => completion (dim S n i) (d.T z)
    A := fun z => withPrefix ι (completion (dim S n i) (d.T z)) (d.B z)
    spans := fun _ => completion_spans _ _
    selected := fun _ => withPrefix_selected _ _ _
    meas := measurable_withPrefix ι (measurable_completion _ d.mT) d.mB }

theorem retains_prefix (D : Design I X W Z) (n i : ℕ) (z : Fin n → Z) (v : Space (U.r (S.J n i))) :
    (U.choose D n i).A z (includeFirst (U.le n i).le v) = (U.slot D n i).B z v :=
  withPrefix_apply _ _ _ _

theorem maximizes (D : Design I X W Z) (n i : ℕ) (z : Fin n → Z)
    (A : Space (S.J n i) →ₗᵢ[ℝ] Space (S.k n i)) :
    criterion ((U.choose D n i).V z) ((U.slot D n i).B z) A ≤
    criterion ((U.choose D n i).V z) ((U.slot D n i).B z) ((U.choose D n i).A z) :=
  ((U.choose D n i).selected z).maximal A

end System

namespace Conditions
variable {U : System S X W} {G : PopulationData U D law} {H : Classes I}
    {T : ℕ → Set I} {s : Smoothness} {α b C : ℝ}
    (h : Conditions G H T s) [Nonempty X]

theorem adaptive_test (ext : h.Literature (U.choose D) b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C) (ha : 0 < α) (ha' : α < 1) :
    ∃ fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I,
      (∀ n i z, fit n i z ∈ restricted S T n i) ∧
      (∀ n i z, ∀ f ∈ restricted S T n i,
        (U.rule (U.choose D) fit).objective i z (fit n i z) ≤
        (U.rule (U.choose D) fit).objective i z f) ∧
      ∃ hm : (U.rule (U.choose D) fit).IsTest α, Guarantees D H law s hm :=
  h.original_test (U.choose D) ext hs ha ha'

end Conditions
end AHT.Raw
