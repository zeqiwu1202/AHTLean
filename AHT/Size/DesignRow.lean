import AHT.Size.Statistics
import AHT.Size.DiagonalRate
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # A row of the triangular array for the size theorem -/

open MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

open Coupling

abbrev Coords (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Space (Z : Type) (n : ℕ) := Fin n → Z × ℝ

/-- Matrices and fits can depend on the entire sample. K and J vary by slot. -/
structure Slot (H W Z : Type) [MeasurableSpace W] (n : ℕ) where
  K : ℕ
  J : ℕ
  z : W → Coords K
  meas : Measurable z
  A : Coords K →L[ℝ] Coords J
  B : Space Z n → Coords K →L[ℝ] Coords J
  fit : Space Z n → H
  d : ℝ
  G : ℝ

/-- A deterministic comparator is shared across slots. Only the oracle
uses the null element h, whose population moment is exactly zero. -/
structure Row (H X W Z : Type) [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] (n : ℕ) where
  D : Design H X W Z
  P : Measure Z
  [prob : IsProbabilityMeasure P]
  h : H
  hₙ : H
  null : D.moment P h = 0
  jhat : Space Z n → ℕ
  selected : Space Z n → ℕ → Prop
  below : ∀ ω i, selected ω i → i < jhat ω
  slot : ℕ → Slot H W Z n
  exceptional : Set (Space Z n)

attribute [instance] Row.prob

variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}

namespace Row
variable (r : Row H X W Z n) (g : Grid)

/-- The success probability in the coupling is chosen using the null and
the comparator. In particular the choice does not depend on the slot. -/
def success : W → ℝ :=
  Classical.choose (extend_design r.D r.P r.h r.hₙ r.null)

def experiment : Experiment where
  Ω := Space Z n
  P := extension r.P n
  jhat := r.jhat
  selected := r.selected
  below := r.below
  feasible i ω := stat r.D (r.slot i).z ((r.slot i).fit ω) ((r.slot i).B ω) (g.law n i).s ω
  star i := auxiliary r.D ((r.slot i).A ∘ (r.slot i).z) r.hₙ r.success (g.law n i).s
  oracle i := stat r.D (r.slot i).z r.h (r.slot i).A (g.law n i).s
  oracle_meas := by
    intro i t
    simp_rw [statistic_eq]
    have hx (k : Fin n) := (evaluation (P := r.P) k).measurable
    have hm : Measurable (fun ω : Space Z n => fun k => (r.D.w (ω k).1, hit r.D r.h (ω k).1)) :=
      measurable_pi_lambda _ fun k => (r.D.w_meas.comp (hx k)).prodMk
        ((conditional_null r.D r.P r.h r.null).ma.comp (hx k))
    exact measurableSet_le ((statistic_meas
      ((r.slot i).A.continuous.measurable.comp (r.slot i).meas) _ _).comp hm) measurable_const

theorem coupled : (r.experiment g).coupled g n := by
  intro i _ t
  obtain ⟨_, _, hl⟩ := Classical.choose_spec (extend_design r.D r.P r.h r.hₙ r.null)
  have he := ((hl n).comp (statistic_meas
    ((r.slot i).A.continuous.measurable.comp (r.slot i).meas) r.D.τ (g.law n i).s)).measure_mem_eq
      (measurableSet_Ioi (a := t))
  change (extension r.P n).real {ω | t < auxiliary _ _ _ _ _ ω} =
    (extension r.P n).real {ω | t < stat _ _ _ _ _ ω}
  simp_rw [statistic_eq]
  exact congrArg ENNReal.toReal he

def inputs (i : ℕ) (h : H) (ω : Space Z n) (k : Fin n) :=
  (r.slot i).B ω (observed r.D (r.slot i).z h k ω)

def objective (i : ℕ) (h : H) (ω : Space Z n) := ‖Transfer.avg (r.inputs i h ω)‖ ^ 2

def split (C : ℝ) : Comparison.Split (r.experiment g) where
  fitted i ω := stat r.D (r.slot i).z r.hₙ ((r.slot i).B ω) (g.law n i).s ω
  oracle i := stat r.D (r.slot i).z r.hₙ (r.slot i).A (g.law n i).s
  diagonal i ω := Restricted.empirical
    (fun k => ‖r.inputs i r.hₙ ω k‖ ^ 2 - ‖r.inputs i ((r.slot i).fit ω) ω k‖ ^ 2) /
      (weight r.D.τ * (g.law n i).s)
  good i := {ω | ‖(adjoint ((r.slot i).B ω)).comp ((r.slot i).B ω) -
    (adjoint (r.slot i).A).comp (r.slot i).A‖ ≤ (r.slot i).d}
  cost i := (r.slot i).d / (weight r.D.τ * (g.law n i).s) *
    ((r.slot i).K + C ^ 2 + (r.slot i).G ^ 2)
  exceptional := r.exceptional

theorem compare (C : ℝ) (hn : 0 < n) (i : ℕ) (ω : Space Z n)
    (h : r.objective i ((r.slot i).fit ω) ω ≤ r.objective i r.hₙ ω) :
    (r.experiment g).feasible i ω ≤ (r.split g C).fitted i ω + (r.split g C).diagonal i ω := by
  have he := Restricted.compare hn (x := r.inputs i ((r.slot i).fit ω) ω)
    (y := r.inputs i r.hₙ ω) (mul_pos (weight_pos r.D) (g.law n i).spos) h 0
  rw [sub_zero, sub_zero] at he
  exact he

theorem compare_slack (C : ℝ) (hn : 0 < n) (i : ℕ) (ω : Space Z n)
    (h : r.objective i ((r.slot i).fit ω) ω ≤ r.objective i r.hₙ ω + C ^ 2 / n) :
    (r.experiment g).feasible i ω ≤ (r.split g C).fitted i ω + (r.split g C).diagonal i ω +
      C ^ 2 / (weight r.D.τ * (g.law n i).s) :=
  Restricted.compare_slack hn (x := r.inputs i ((r.slot i).fit ω) ω)
    (y := r.inputs i r.hₙ ω) (mul_pos (weight_pos r.D) (g.law n i).spos) h

end Row
end AHT.Size
