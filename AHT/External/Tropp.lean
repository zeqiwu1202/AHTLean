import AHT.External.Empirical
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Real ContinuousLinearMap Module
namespace AHT.Empirical

/-- Tropp (2015), Theorem 6.1.1, (6.1.2) and (6.1.4), for n iid real
rectangular matrices. The variance upper bound is expressed by testing
both positive second moments against every vector. L, v and t are positive.
doi:10.1561/2200000048 -/
def MatrixBernstein (Z E F : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] : Prop :=
  ∀ (μ : Measure Z) [IsProbabilityMeasure μ] (Y : Z → E →L[ℝ] F) (L v : ℝ),
    0 < L → 0 < v → StronglyMeasurable Y → (∫ z, Y z ∂μ) = 0 →
    (∀ z, ‖Y z‖ ≤ L) →
    (∀ x : E, ∫ z, ‖Y z x‖^2 ∂μ ≤ v * ‖x‖^2) →
    (∀ y : F, ∫ z, ‖adjoint (Y z) y‖^2 ∂μ ≤ v * ‖y‖^2) →
    ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (iid μ n).real {z | t ≤ ‖∑ i, Y (z i)‖} ≤
        ((finrank ℝ E : ℝ) + finrank ℝ F) * exp (-(t^2/2) / (n*v + L*t/3))

end AHT.Empirical
