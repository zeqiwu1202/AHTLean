import AHT.Geometry.Signal
import AHT.Raw.Primitives

/-! Comparison with the first J instruments under the reference distribution of departures. -/
noncomputable section
open MeasureTheory Module
open AHT.Raw AHT.RES AHT.Spectral AHT.Covariance
namespace AHT.Guided

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
    {U : System S X W} (g : Grams U D law) (n : ℕ) (p : P) (i : ℕ)

/-- The columns of B_{K,J} form an orthonormal frame in the K-dimensional space. -/
def prefixFrame : Space (S.J n i) →ₗᵢ[ℝ] Space (S.k n i) :=
  (g.k n p i).standard.kept (includeFirst (S.more n i).le)

theorem prefix_instruments (w : W) :
    analysisMap (prefixFrame g n p i) ((g.k n p i).standard.N (U.b (S.k n i) w)) =
      ((g.k n p i).standard.sub (includeFirst (S.more n i).le)).N (U.b (S.J n i) w) := by
  rw [prefixFrame, Standard.kept_eq]
  congr 1
  exact PiLp.ext fun j => (prefix_apply _ _ j).trans (U.nested _ _ _ w j)

theorem prefix_criterion :
    criterion (g.V n p i) (g.B n p i) (prefixFrame g n p i) ≤
      criterion (g.V n p i) (g.B n p i) (g.A n p i) :=
  g.maximal n p i _

def average (σ : Measure (Coeff (Space (S.J n i)) (Space (U.r (S.J n i)))))
    (A : Space (S.J n i) →ₗᵢ[ℝ] Space (S.k n i)) :=
  ∫ x, ‖∫ z, drift (g.V n p i) (g.B n p i) ((g.k n p i).standard.white z) x •
      analysisMap A ((g.k n p i).standard.white z) ∂(law p : Measure Z)‖^2 ∂σ

theorem average_gain (a : Geometry g)
    {σ : Measure (Coeff (Space (S.J n i)) (Space (U.r (S.J n i))))} [IsProbabilityMeasure σ]
    (hσ : SphereLaw σ) :
    average g n p i σ (prefixFrame g n p i) ≤ average g n p i σ (g.A n p i) := by
  have h := (a.pair n p i).dictionary.wy
  have hp : 0 < (finrank ℝ (Space (S.J n i)) : ℝ) +
      finrank ℝ (Space (U.r (S.J n i))) := by
    simp only [finrank_euclideanSpace_fin]
    have := S.Jpos n i
    positivity
  apply le_of_mul_le_mul_left _ hp
  exact (sphere_criterion (g.V n p i) (g.B n p i) (prefixFrame g n p i) h hσ).le.trans
    ((prefix_criterion g n p i).trans
      (sphere_criterion (g.V n p i) (g.B n p i) (g.A n p i) h hσ).ge)

end AHT.Guided
