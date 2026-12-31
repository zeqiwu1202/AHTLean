import AHT.LowerBound.Sobolev

/-! Three lower bounds with the Sobolev estimates proved from Plancherel.
The two structural spaces are parameterized by their representatives,
restriction to the full support and the hypotheses of Assumption 3.2. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {W : Set (Point d)} {r : ℕ} {f R α : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y}

theorem sobolev_dense [IsProbabilityMeasure μ]
    (Z : InstrumentDomain W A w)
    (I : Interior H K Y) (P : DirectLift Q Y (localSize (m*s) 0))
    (M : Geometry H K cD δ₀)
    (hm : 0 < m) (hi : (interior U).Nonempty) (hs : 0 ≤ s) (hw : 0 < w) (hsw : s ≤ w)
    (hx : μ ≪ ξ) (hf : 0 < f) (hR : 0 < R) (hα : α < 1) :
    ((design d X B H.level).problem K
      (regular K H.level ξ (volume.restrict W) A f R)).randomBound (denseRate w) α := by
  obtain ⟨_,⟨S⟩⟩ := sobolev_controls Q Z hm hi hs hw.le (r := 0) (by simp; positivity)
  exact minimax_dense S I P M hs hw hsw hx hf hR hα

variable {k : ℕ} {V : Set (Point k)} {Q' : Rectangle μ V} {H' : Baseline Q' B τ}
    {u c' δ' : ℝ}

theorem sobolev_finite [IsProbabilityMeasure μ] (Z : InstrumentDomain W A w)
    (L : LocalExtension I (localSize (m*s) r)) (M : Geometry H K cD δ₀)
    (I' : Interior H' K Y) (P : DirectLift Q' Y (localSize (k*u) 0))
    (M' : Geometry H' K c' δ')
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, H.h.val x + ε ≤ B)
    (hm : 0 < m) (hi : (interior U).Nonempty) (hk : 0 < k) (hj : (interior V).Nonempty)
    (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s) (hu : 0 ≤ u) (hw : 0 < w) (huw : u ≤ w)
    (hx : μ ≪ ξ) (hf : 0 < f) (hR : 0 < R) :
    Individual ((design d X B H.level).problem K
      (regular K H.level ξ (volume.restrict W) A f R)) s w := by
  obtain ⟨_,⟨S⟩⟩ := sobolev_controls Q Z hm hi hs hw.le hr
  obtain ⟨_,⟨S'⟩⟩ := sobolev_controls Q' Z hk hj hu hw.le (r := 0) (by simp; positivity)
  exact minimax_finite S L M S' I' P M' hb hs hu hw huw hx hf hR

end AHT.LowerBound
