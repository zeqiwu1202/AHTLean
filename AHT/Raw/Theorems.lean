import AHT.Raw.Regular
import AHT.Main.Selected
import AHT.External.Canonical
import AHT.External.ChiSquare
import AHT.Size.StandaloneChernoff

/-! Upper theorem with explicit published results, independent of the
structural class, sieves, laws, moment bounds and test. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
open External Size

structure Published (X W Z : Type) [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] : Prop where
  bousquet : Empirical.Bousquet Z ℕ
  hanOne : ∀ a L, Empirical.HanOne.{0,0} a L
  vdw : Empirical.VanDerVaartWellner.{0,0}
  tropp : ∀ j k, Empirical.MatrixBernstein Z (Space j) (Space k)
  gine : ∀ n : ℕ, GineNicklUpper (Fin n → Z) ((X × W) × ℝ)
  berryEsseen : BerryEsseen
  dobler : ∀ n j (μ : Measure (Fin n → Z × ℝ)) [IsProbabilityMeasure μ]
    (Y : Fin n → (Fin n → Z × ℝ) → Space j) (J : ℝ),
    Graph.Dobler μ Y J

variable {U : System S X W} {G : PopulationData U D law} {H : Classes I}
  {T : ℕ → Set I} {s : Smoothness} {α C : ℝ}

theorem Published.provides (p : Published X W Z) (h : Conditions G H T s)
    (Q : U.Selection D) : ∃ b, h.Literature Q b := by
  obtain ⟨b,hb⟩ := tails Size.GammaLaw.concentration p.berryEsseen
  refine ⟨b,⟨p.bousquet,fun _ _ => p.hanOne _ _,p.vdw,
    ⟨2*coef,fun n => canonical (p.gine n)⟩,?_⟩,
    ⟨p.bousquet,p.vdw,p.hanOne _ _⟩,hb,?_⟩
  · exact fun _ _ => ⟨p.tropp _ _,p.tropp _ _,p.tropp _ _,p.tropp _ _⟩
  · exact fun _ _ _ => p.dobler _ _ _ _ _

variable [Nonempty X] {g : Grams U D law}

/-- Theorem 3.2 for the guided test on the original observations. -/
theorem conditional_moment_power (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I,
      (∀ n i z, fit n i z ∈ restricted S T n i) ∧
      (∀ n i z, ∀ f ∈ restricted S T n i,
        (U.rule (U.choose D) fit).objective i z (fit n i z) ≤
        (U.rule (U.choose D) fit).objective i z f) ∧
      ∃ hm : (U.rule (U.choose D) fit).IsTest α, Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h (U.choose D)
  exact h.adaptive_test ext hs ha ha'

/-- Proposition C.1. The comparison is needed only at the random
selected indices. The guarantees concern the given sample test. -/
theorem regularized_selected_fit (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1)
    {ν : Measure X} [IsProbabilityMeasure ν] {L : Set (X → ℝ)} {r : ℕ → ℝ}
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule (U.choose D) fit).IsTest α)
    (hf : SelectedPenalized (U.rule (U.choose D) fit) T ν L r) : Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h (U.choose D)
  let b := (h.sieves (U.choose D) fit).fitConditions hs.nonempty
    (System.measurable_gram (U.choose D) fit) (System.measurable_singular (U.choose D) fit)
  exact NPQIV.regularized_selected_fit (h.sieves (U.choose D) fit)
    (h.inputs (U.choose D) ext fit) hs ha ha' hm hf b.rule.fit b.mem b.optimal

/-- Proposition C.1 for a given penalized restricted fit. -/
theorem regularized_restricted_fit (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1)
    {ν : Measure X} [IsProbabilityMeasure ν] {L : Set (X → ℝ)} {r : ℕ → ℝ}
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule (U.choose D) fit).IsTest α)
    (hf : Penalized (U.rule (U.choose D) fit) T ν L r) : Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h (U.choose D)
  exact h.regularized_test _ ext hs ha ha' hm hf

/-- Theorem 3.2 for any measurable rejection rule using an exact
restricted minimizer at the selected dimensions, with arbitrary ties. -/
theorem conditional_moment_power_selected (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule (U.choose D) fit).IsTest α)
    (hf : ∀ᶠ n in Filter.atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule (U.choose D) fit).singular n z),
      fit n i z ∈ restricted S T n i ∧ ∀ f ∈ restricted S T n i,
      (U.rule (U.choose D) fit).objective i z (fit n i z) ≤
        (U.rule (U.choose D) fit).objective i z f) :
    Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h (U.choose D)
  let b := (h.sieves (U.choose D) fit).fitConditions hs.nonempty
    (System.measurable_gram (U.choose D) fit) (System.measurable_singular (U.choose D) fit)
  exact NPQIV.exact_selected_fit (h.sieves (U.choose D) fit)
    (h.inputs (U.choose D) ext fit) hs ha ha' hm hf b.rule.fit b.mem b.optimal

end AHT.Raw
