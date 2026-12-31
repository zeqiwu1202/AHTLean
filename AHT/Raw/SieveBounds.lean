import AHT.Raw.Universal

/-! Assumption 3.4. Restrict the projection bound to the retained prefix
and choose bounded brackets without changing the entropy bound. -/
noncomputable section
open MeasureTheory
open AHT.RES AHT.NPQIV
namespace AHT.Raw

open Power
section Bounded
variable {X : Type} [MeasurableSpace X] {G : Set (X → ℝ)} {K ε : ℝ}

/-- A nonempty bracket of width at most one around an element of a
bounded class has bounded endpoints, including at exceptional points. -/
theorem endpoints (b : Bracket X) {f : X → ℝ} (h : b.Contains f) (w : b.Narrow ε)
    (hw : ε ≤ 1) (hf : ∀ x, |f x| ≤ K) (x : X) :
    |b.lo x| ≤ K+1 ∧ |b.hi x| ≤ K+1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf x)
  have h₃ := h.1 x
  have h₄ := h.2 x
  have h₅ := w x
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Preserve the cardinality. Every unused label can point to any
occupied bracket. No compactness of the function class is needed. -/
theorem bounded_cover (hc : Cover G ε) (h1 : ε ≤ 1) (hne : G.Nonempty)
    (h : ∀ f ∈ G, ∀ x, |f x| ≤ K) :
    ∃ c : Cover G ε, Fintype.card c.Index = Fintype.card hc.Index ∧
      ∀ i x, |(c.bracket i).lo x| ≤ K+1 ∧ |(c.bracket i).hi x| ≤ K+1 := by
  classical
  obtain ⟨f,hf⟩ := hne
  obtain ⟨j,hj⟩ := hc.covers f hf
  let used (i : hc.Index) := ∃ g ∈ G, (hc.bracket i).Contains g
  let pick (i : hc.Index) := if used i then i else j
  have hit (i) : used (pick i) := by
    unfold pick
    split
    · assumption
    · exact ⟨f,hf,hj⟩
  let c : Cover G ε := {
    Index := hc.Index
    bracket := fun i => hc.bracket (pick i)
    ordered := fun i => hc.ordered _
    width := fun i => hc.width _
    covers := by
      intro g hg
      obtain ⟨i,hi⟩ := hc.covers g hg
      have ht : pick i = i := if_pos (show used i from ⟨g,hg,hi⟩)
      exact ⟨i,by simpa only [ht] using (show (hc.bracket i).Contains g from hi)⟩ }
  refine ⟨c,rfl,?_⟩
  intro i x
  obtain ⟨g,hg,hi⟩ := hit i
  exact endpoints _ hi (hc.width _) h1 (h g hg) x
end Bounded

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
    {U : System S X W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
    {s : Smoothness} {α B M b c C K : ℝ}

theorem bounded_entropy (hK : 0 ≤ K) (env : ∀ f ∈ H.restricted, ∀ x, |D.eval f x| ≤ K)
    (ent : Empirical.sieveEntropy D H.restricted M s.q) :
    Regularization.BoundedEntropy D H.restricted M s.q := by
  intro ε hε h1
  have raw : ∃ u : Cover (D.eval '' H.restricted) ε,
      Real.log (Fintype.card u.Index) ≤ M *
        (if s.q = 0 then Real.log (Real.exp 1 / ε) else ε^(-s.q)) := by
    unfold Empirical.sieveEntropy at ent
    split at ent <;> rename_i hq <;> simpa only [hq, if_true, if_false] using ent ε hε h1
  obtain ⟨u,hu⟩ := raw
  have hb : ∀ f ∈ D.eval '' H.restricted, ∀ x, |f x| ≤ K := by
    rintro _ ⟨f,hf,rfl⟩
    exact env f hf
  obtain ⟨v,hcard,hv⟩ := bounded_cover u h1 (H.inhabited.image _) hb
  refine ⟨v,fun i => ⟨K+1, by positivity, hv i⟩,?_⟩
  rwa [hcard]

/-- The projection hypothesis ranges over every positive dictionary size.
Square integrability identifies its span in the law-specific L² space. -/
def ProjectionBound (D : Design I X W Z) (U : System S X W) (law : P → ProbabilityMeasure Z)
    (H : Classes I) (w c C : ℝ) : Prop :=
  ∀ p k, 1 ≤ k → ∃ hk : SquareIntegrable (law p) (U.b k ∘ D.w), ∀ f ∈ H.restricted,
    c * ‖D.moment (law p : Measure Z) f‖ - C * (k : ℝ)^(-w) ≤
      ‖(spanOf hk).starProjection (D.moment (law p : Measure Z) f)‖

theorem ProjectionBound.retained (G : PopulationData U D law)
    (h : ProjectionBound D U law H s.w c C) (n : ℕ) (p : P) (i : ℕ) (f : I) (hf : f ∈ H.restricted) :
    c * ‖D.moment (law p : Measure Z) f‖ - C * (U.r (S.J n i) : ℝ)^(-s.w) ≤
      ‖(spanOf (G.square n p i)).starProjection (D.moment (law p : Measure Z) f)‖ := by
  obtain ⟨_, bound⟩ := h p _ (U.pos _ (S.Jpos n i))
  exact bound f hf

/-- Theorem 3.2 with a common entropy and null approximation constant M. -/
theorem test_of_sieve_bounds [Nonempty X] (pub : Published X W Z) (a : Geometry g)
    (hB : 0 < B) (density : ∀ p, D.ConditionalDensity (law p : Measure Z) B)
    (hb : 0 < b) (retained : ∀ n i, b * S.J n i ≤ U.r (S.J n i))
    (hK : 0 ≤ K) (env : ∀ f ∈ H.restricted, ∀ x, |D.eval f x| ≤ K)
    (ent : Empirical.sieveEntropy D H.restricted M s.q)
    (sub : ∀ k, 1 ≤ k → T k ⊆ H.restricted)
    (meas : ∀ k, 1 ≤ k → Power.PointwiseMeasurable (D.score '' T k))
    (hw : 3/4 + S.a < s.w) (hc : 0 < c) (hC : 0 ≤ C)
    (proj : ProjectionBound D U law H s.w c C)
    (hs : Size.Comparator.Sieves D (underNull D H law) T M)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : ∀ᶠ n in Filter.atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧ ∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) ≤ (U.rule Q fit).objective i z f) :
    Guarantees D H law s hm := by
  let h : Conditions a.data H T s :=
    ⟨B,M,b,c,C,hB,hs.nonneg,hb,hc,hC,hw,density,bounded_entropy hK env ent,
      sub,meas,retained,proj.retained a.data⟩
  exact conditional_moment_power_any pub a h hs ha ha' Q hm hf

end AHT.Raw
