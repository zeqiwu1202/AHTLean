import AHT.LowerBound.FourierMinimax

/-! Standalone randomized testing statements of Lemmas A.3 and A.5.
Lemma A.4 is FourierSpace.general_dense. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.FourierSpace
open Bump

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u w s τ M f : ℝ}

variable {D : StructuralDomain X}
    {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {H : Ball X (flatten m n) hp R}
    (Z : Primitives D H cD δ₀) (I : Instruments W)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (hu : 1/2 < u) (huw : u ≤ w)
    (hf : 0 < f) (hM : 0 < M)
include Z hf hM


theorem general_boundary (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s) :
    (canonicalProblem H.classes ht X W (I.realization (hu.trans_le huw)) f M).riskToOne
      (boundaryRate s w) :=
  (individual_bounds Z I ht hu huw hf hM L hr).boundary

theorem threshold_lower (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s) (h : CaiLow) :
    (canonicalProblem H.classes ht X W (I.realization (hu.trans_le huw)) f M).riskToOne
      (thresholdRate s) :=
  (individual_bounds Z I ht hu huw hf hM L hr).threshold h

end AHT.LowerBound.FourierSpace
