import AHT.Raw.System
import AHT.Power.MeasurableFitTheorem

/-! Transfer from the original dictionaries to the uniform probability bounds. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
variable {U : System S X W}

structure PopulationData (U : System S X W) (D : Design I X W Z)
    (law : P → ProbabilityMeasure Z) where
  L : ℝ
  pos : 0 < L
  pair : ∀ n p i, Pair (U.slot D n i) (law p : Measure Z) L (S.J n i) S.c
  envelope : ∀ n p i w, ‖(pair n p i).k.N (U.b (S.k n i) w)‖^2 ≤ L * S.J n i
  singular : ∀ n p i, S.σ p (S.J n i) =
    minStretch (cross (law p) (pair n p i).x.white (pair n p i).k.white)

namespace PopulationData
variable (H : PopulationData U D law) (Q : U.Selection D)
    (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I)

def family : Family S (fun p => (law p : Measure Z)) where
  D := H.L
  pos := H.pos
  retained := U.r
  nonempty := U.pos
  dict n p i := (H.pair n p i).dictionary
  pop n p i := (H.pair n p i).population
  sample n p i z := (H.pair n p i).sample (Q n i) z
  singular := H.singular

def coordinates : Coordinates (U.rule Q fit) (H.family Q) where
  basis n p i w := (H.pair n p i).k.N (U.b (S.k n i) w)
  measurable n p i := (H.pair n p i).k.N.continuous.measurable.comp (U.mb _)
  same _ _ _ := rfl
  envelope := H.envelope
  singular n p z := by
    funext i
    exact congrArg minStretch ((H.pair n p i).sample_eq (Q n i) z).symm
  convert n p i z w := (H.pair n p i).loading_eq (Q n i) z (U.b (S.k n i) w)

end PopulationData
end AHT.Raw
