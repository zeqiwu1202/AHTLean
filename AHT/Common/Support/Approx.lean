import AHT.Common.Support.Dictionary
import AHT.Common.Support.CubeSpace

/-! The cube approximation inequality for the first n columns of a
dictionary. The same statement is used before and after pullback. -/
noncomputable section
open MeasureTheory
namespace AHT.Common.Support

def CubeApprox {κ d : ℕ} (E : BRS.Dictionary κ d (CubeL2 d)) {w : ℝ}
    (hp : (d:ℝ) < 2 * (d*w)) (M C : ℝ) :=
  ∀ (n : ℕ), 0 < n → ∀ e : CubeSpace hp, ‖e‖ ≤ M →
    ∀ f : CubeL2 d, ⇑f =ᵐ[uniformCube d] onCube hp e →
    ∃ y : BRS.Coords n, ‖f - E.frame n y‖ ≤ (1/2:ℝ)*‖f‖ + C*(n:ℝ)^(-w)

end AHT.Common.Support
