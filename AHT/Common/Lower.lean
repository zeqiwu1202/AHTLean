import AHT.Common.Levels

/-! The lower bound on the exact family of transformed distributions.
The covariate coupling is arbitrary at this stage. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump
open AHT.LowerBound.Resolution AHT.LowerBound.Smoothness
namespace AHT.Common

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ}
    [IsProbabilityMeasure μ]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} {L : LocalExtension I size} {f R ω : ℝ}
    {π : Measure (Point d × X)} [IsProbabilityMeasure π]

def FamilyBound (K : Classes (Candidates X B)) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (ξ : Measure X) (ν : Measure (Point d)) (A : E →ₗ[ℝ] Point d → ℝ) (f R : ℝ)
    (family : ProbabilityMeasure (Model.Obs d X) → Prop) (rate : ℕ → ℝ) : Prop :=
  (∀ q, family q → regular K ht ξ ν A f R q) ∧
    ∀ α : ℝ, α < 1 → ((design d X B ht).problem K family).lowerBound rate α

theorem common_dense (S : LowerBound.Smoothness D Q A size s w)
    (I : Interior H K Y) (P : DirectLift Q Y size) (M : Geometry H K cD δ₀)
    (hs : 0 ≤ s) (hw : 0 < w) (hsw : s ≤ w) (hx : μ ≪ ξ)
    (hX : π.map Prod.snd = μ) (hW : π.map Prod.fst = (D.grid 1 1).law)
    (hc : D.envelope H S.S ≤ C) (N : Mixing B τ C f R ω) :
    FamilyBound K H.level ξ ν A f R (N.family π (Generated D H s w)) (denseRate w) := by
  have a := Generated.originals S H K hx hc π hX hW
  obtain ⟨levels⟩ := Generated.dense (old := Generated D H s w) (fun _ h => h) S I P M hs hw hsw
  exact ⟨fun _ h => N.valid a h,fun _ ha => N.dense a levels hw ha⟩

variable {k : ℕ} {V : Set (Point k)} {Q' : Rectangle μ V} {H' : Baseline Q' B τ}
    {D' : Domains V ν} {size' : (Point k → ℝ) → ℝ} {u c' δ' : ℝ}

def both (D : Domains U ν) (H : Baseline Q B τ) (s : ℝ)
    (D' : Domains V ν) (H' : Baseline Q' B τ) (u w : ℝ) (p : ProbabilityMeasure (Model.Obs d X)) :=
  Generated D H s w p ∨ Generated D' H' u w p

theorem common_finite (S : LowerBound.Smoothness D Q A size s w)
    (L : LocalExtension I size) (M : Geometry H K cD δ₀)
    (S' : LowerBound.Smoothness D' Q' A size' u w) (I' : Interior H' K Y)
    (P : DirectLift Q' Y size') (M' : Geometry H' K c' δ')
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, H.h.val x + ε ≤ B)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hw : 0 < w) (huw : u ≤ w) (hx : μ ≪ ξ)
    (hX : π.map Prod.snd = μ) (hW : π.map Prod.fst = (D.grid 1 1).law)
    (hW' : π.map Prod.fst = (D'.grid 1 1).law)
    (hc : D.envelope H S.S ≤ C) (hc' : D'.envelope H' S'.S ≤ C)
    (ca : CaiLow) (N : Mixing B τ C f R ω) :
    FamilyBound K H.level ξ ν A f R (N.family π (both D H s D' H' u w)) (lowerRate s w) := by
  let old := both D H s D' H' u w
  have a := Generated.originals S H K hx hc π hX hW
  have a' := Generated.originals S' H' K hx hc' π hX hW'
  have joint : Originals K H.level ξ ν A C π old := by
    refine ⟨a.bound,?_,?_,?_⟩
    · exact fun p h => Or.elim h (a.regular p) (a'.regular p)
    · exact fun p h => Or.elim h (a.x p) (a'.x p)
    · exact fun p h => Or.elim h (a.w p) (a'.w p)
  obtain ⟨z⟩ := Generated.dense (old := old) (fun _ h => Or.inr h) S' I' P M' hu hw huw
  obtain ⟨levels⟩ := Generated.finite (old := old) (fun _ h => Or.inl h) S L M hs hb z
  exact ⟨fun _ h => N.valid joint h,fun _ ha => N.finite joint levels ca hs hw ha⟩

end AHT.Common
