import AHT.Common.Support.Moments

/-! Prescribe both Sobolev balls simultaneously on the actual common
families. The scalar envelope is fixed before choosing the coupling,
mixture weight, sample size, or test level. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support.Frame
variable {d m r : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {W : Set (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w C f M ω : ℝ} {H : Baseline Q B τ} {K : Classes (Candidates X B)}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : E →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} (F : Frame W) (P : Window U) (hw : 1/2 < w)

def TwoBounds (F : Frame W) (hw : 1/2 < w) (K : Classes (Candidates X B))
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (μ ξ : Measure X)
    (old : ProbabilityMeasure (Model.Obs d X) → Prop) (rate : ℕ → ℝ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (π : Measure (Point d × X)) [IsProbabilityMeasure π],
    π.map Prod.snd = μ → π.map Prod.fst = Uniform.law volume W →
    ∀ {f M ω : ℝ} (N : Mixing B τ C f M ω),
    FamilyBound K ht ξ (volume.restrict W) (F.I.realization hw) f M (N.family π old) rate ∧
    ∀ q, N.family π old q →
      (q : Measure (Model.Obs d X)).map Prod.fst = Uniform.law volume W ∧ F.cubeBall hw K ht M q

variable [IsProbabilityMeasure μ]

theorem dense (I : Interior H K Y) (A : DirectLift Q Y (localSize (m*s) 0))
    (G : Geometry H K cD δ₀) (hs : 0 ≤ s) (hsw : s ≤ w) (hx : μ ≪ ξ) :
    F.TwoBounds hw K H.level μ ξ (Generated (F.domain P) H s w) (denseRate w) := by
  have hr : ((0:ℕ):ℝ) ≤ m*s := by simp; positivity
  obtain ⟨S⟩ := F.control P hw Q hs hr
  let C := max ((F.domain P).envelope H S.S) (F.cubeEnvelope (w := w) P H)
  have hc : (F.domain P).envelope H S.S ≤ C := le_max_left _ _
  have hc' : F.cubeEnvelope (w := w) P H ≤ C := le_max_right _ _
  refine ⟨C,((F.domain P).envelope_one H S.S).trans hc,?_⟩
  intro π _ hX hW f M ω N
  exact ⟨common_dense S I A G hs (by linarith) hsw hx hX hW hc N,
    fun _ h => F.generated P hw hs hr hX hW hc' N h⟩

variable {k : ℕ} {V : Set (Point k)} {Q' : Rectangle μ V} {H' : Baseline Q' B τ}
    {u c' δ' : ℝ}

theorem finite (P' : Window V)
    (L : LocalExtension I (localSize (m*s) r)) (G : Geometry H K cD δ₀)
    (I' : Interior H' K Y) (A : DirectLift Q' Y (localSize (k*u) 0)) (G' : Geometry H' K c' δ')
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, H.h.val x + ε ≤ B)
    (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s) (hu : 0 ≤ u) (huw : u ≤ w) (hx : μ ≪ ξ) (ca : CaiLow) :
    F.TwoBounds hw K H.level μ ξ (both (F.domain P) H s (F.domain P') H' u w)
      (lowerRate s w) := by
  have hr' : ((0:ℕ):ℝ) ≤ k*u := by simp; positivity
  obtain ⟨S⟩ := F.control P hw Q hs hr
  obtain ⟨S'⟩ := F.control P' hw Q' hu hr'
  let C := max (max ((F.domain P).envelope H S.S) ((F.domain P').envelope H' S'.S))
    (max (F.cubeEnvelope (w := w) P H) (F.cubeEnvelope (w := w) P' H'))
  have ha : (F.domain P).envelope H S.S ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hb' : (F.domain P').envelope H' S'.S ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc : F.cubeEnvelope (w := w) P H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hd : F.cubeEnvelope (w := w) P' H' ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,((F.domain P).envelope_one H S.S).trans ha,?_⟩
  intro π _ hX hW f M ω N
  refine ⟨common_finite S L G S' I' A G' hb hs hu (by linarith) huw hx hX hW hW ha hb' ca N,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  rcases hp with hp|hp
  · exact F.generated P hw hs hr hX hW hc N ⟨p,hp,rfl⟩
  exact F.generated P' hw hu hr' hX hW hd N ⟨p,hp,rfl⟩

end AHT.Common.Support.Frame
