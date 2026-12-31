import AHT.Power.MeasurableFitRule
import AHT.Main.Power

/-!
# The exact fit on the restricted dimension of the main theorem

The same selected rule uses no law-specific data. Changing the fit
leaves the dictionary and all the hypotheses on the sieves unchanged.
-/

noncomputable section
open MeasureTheory Filter

namespace AHT.NPQIV

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
    {G : RES.Family S (fun p => (law p : Measure Z))} {A : Rule S D}
    {R : Coordinates A G} {H : Classes I} {T : ℕ → Set I} {s : Smoothness}

theorem Sieves.fitConditions (h : Sieves R H T s)
    (he : ∀ k, 1 ≤ k → (T k).Nonempty) (hg : A.GramMeasurable)
    (hm : ∀ n i, Measurable fun z => A.singular n z i) :
    A.FitConditions (restricted S T) where
  gram := hg
  singular := hm
  nonempty n i := he _ (index_pos S n i)
  measurable n i := h.measurable _ (index_pos S n i)

namespace Rule.FitConditions

variable (a : A.FitConditions (restricted S T))

theorem feasible : Feasible a.rule T :=
  Eventually.of_forall fun n i z => a.mem n i z

def sieves (h : Sieves R H T s) : Sieves (a.coordinates R) H T s where
  B := h.B
  M := h.M
  b := h.b
  c := h.c
  C := h.C
  hB := h.hB
  hM := h.hM
  hb := h.hb
  hc := h.hc
  hC := h.hC
  hw := h.hw
  F := h.F
  entropy := h.entropy
  subset := h.subset
  measurable := h.measurable
  retained := h.retained
  approximation := h.approximation

end Rule.FitConditions

/-- Start only with the observed singular values and instruments. No
measurable fit is needed as input. -/
theorem exists_measurable_rule (S : RES.Scan P) (D : Design I X W Z) (T : ℕ → Set I)
    (σ : ∀ n, (Fin n → Z) → ℕ → ℝ)
    (b : ∀ n i, (Fin n → Z) → W → RES.Space (S.J n i))
    (he : ∀ k, 1 ≤ k → (T k).Nonempty)
    (hs : ∀ k, 1 ≤ k → Power.PointwiseMeasurable (D.score '' T k))
    (hm : ∀ n i, Measurable fun z => σ n z i)
    (hg : ∀ n i (k l : Fin n), Measurable fun z : Fin n → Z =>
      inner ℝ (b n i z (D.w (z k))) (b n i z (D.w (z l)))) :
    ∃ A : Rule S D, A.singular = σ ∧ A.instrument = b ∧ (∀ α, A.IsTest α) ∧
      (∀ n i z, A.fit n i z ∈ restricted S T n i) ∧
      ∀ n i (z : Fin n → Z), ∀ f ∈ restricted S T n i,
        A.objective i z (A.fit n i z) ≤ A.objective i z f := by
  obtain ⟨g,_⟩ := he 1 le_rfl
  let A : Rule S D := ⟨σ,b,fun _ _ _ => g⟩
  have a : A.FitConditions (restricted S T) :=
    ⟨hg,hm,fun n i => he _ (index_pos S n i),fun n i => hs _ (index_pos S n i)⟩
  exact ⟨a.rule,rfl,rfl,a.isTest,a.mem,a.optimal⟩

end AHT.NPQIV
