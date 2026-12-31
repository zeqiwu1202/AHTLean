import AHT.LowerBound.Individual
import AHT.LowerBound.DenseAttain
import AHT.LowerBound.LocalAttain

/-! Lower bounds in one fixed NPQIV problem. The hypotheses concern
only the two function spaces, local structure, geometry, the two
marginals and the explicit external input on symmetric priors. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ} (S : Smoothness D Q A size s w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} {L : LocalExtension I size}
    {f R α : ℝ}

include S

theorem minimax_dense [IsProbabilityMeasure μ]
    (I : Interior H K Y) (P : DirectLift Q Y size) (M : Geometry H K cD δ₀)
    (hs : 0 ≤ s) (hw : 0 < w) (hsw : s ≤ w) (hx : μ ≪ ξ)
    (hf : 0 < f) (hR : 0 < R) (hα : α < 1) :
    ((design d X B H.level).problem K (regular K H.level ξ ν A f R)).randomBound
      (denseRate w) α := by
  obtain ⟨L⟩ := S.dense I P M hs hw hsw hx (le_refl _)
  exact individual_dense H.level L H.bound hf hR (D.envelope_one H S.S) hw hα

variable {k : ℕ} {V : Set (Point k)} {Q' : Rectangle μ V} {H' : Baseline Q' B τ}
    {D' : Domains V ν} {size' : (Point k → ℝ) → ℝ} {u c' δ' : ℝ}

theorem minimax_finite [IsProbabilityMeasure μ]
    (L : LocalExtension I size) (M : Geometry H K cD δ₀)
    (S' : Smoothness D' Q' A size' u w) (I' : Interior H' K Y)
    (P : DirectLift Q' Y size') (M' : Geometry H' K c' δ')
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, H.h.val x + ε ≤ B)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hw : 0 < w) (huw : u ≤ w)
    (hx : μ ≪ ξ) (hf : 0 < f) (hR : 0 < R) :
    Individual ((design d X B H.level).problem K (regular K H.level ξ ν A f R)) s w := by
  let C := max (D.envelope H S.S) (D'.envelope H' S'.S)
  have hc : 1 ≤ C := (D.envelope_one H S.S).trans (le_max_left _ _)
  have h₀ : D.envelope H S.S ≤ C := le_max_left _ _
  have h₁ : D'.envelope H' S'.S ≤ C := le_max_right _ _
  obtain ⟨Z⟩ := S'.dense I' P M' hu hw huw hx h₁
  obtain ⟨U⟩ := S.finite L M hs hx h₀ hb Z
  exact individual H.level U H.bound hf hR hc hs hw

end AHT.LowerBound
