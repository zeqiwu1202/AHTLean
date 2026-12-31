import AHT.Raw.SieveBounds
import AHT.LowerBound.FourierBall

/-! Specialization to the Sobolev ball of Section 2.1. -/
noncomputable section
open MeasureTheory
open AHT.RES AHT.Raw AHT.NPQIV AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Consequences
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
    {U : System S X W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
    {s : Smoothness} {α B M b c C : ℝ}

/-- Point evaluation on the structural ball supplies the envelope in
the bracketing argument for both smoothness regimes. -/
theorem test_of_sobolev_ball [Nonempty X] {d : ℕ} {p R : ℝ}
    {Ω : Set X} {π : X → Point d} {hp : (d:ℝ) < 2*p} (hr : 0 < R) (pub : Published X W Z) (a : Geometry g)
    (hB : 0 < B) (density : ∀ p, D.ConditionalDensity (law p : Measure Z) B)
    (hb : 0 < b) (retained : ∀ n i, b * S.J n i ≤ U.r (S.J n i))
    (ball : ∀ f ∈ H.restricted, ∃ φ : FourierSpace.Space Ω π hp, ‖φ‖ ≤ R ∧
      FourierSpace.eval Ω π hp φ = D.eval f)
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
  apply test_of_sieve_bounds pub a hB density hb retained (FourierSpace.bound_pos hp hr.le).le
    _ ent sub meas hw hc hC proj hs ha ha' Q hm hf
  intro f h x
  obtain ⟨φ, hφ, eq⟩ := ball f h
  rw [← eq]
  exact (le_add_of_nonneg_right zero_le_one).trans (FourierSpace.slack φ hφ x)

end AHT.Consequences
