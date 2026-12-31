import AHT.Raw.Theorems

/-! Theorem 3.2 and Proposition C.1 with arbitrary choices of sample
frames and arbitrary ties among the minimizers at the selected indices. -/
noncomputable section

namespace AHT.Spectral
open AHT.Power.MatrixOps
variable {E F R : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]

/-- The sample argmax imposes precisely the selected-subspace condition,
even with repeated singular values and rank-deficient structural directions. -/
theorem maximizer_iff (ι : R →ₗᵢ[ℝ] E) (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (A : E →ₗᵢ[ℝ] F) :
    (∀ A', criterion V B A' ≤ criterion V B A) ↔ Selected V B A := by
  refine ⟨fun h => (criterion_eq V B A).mp (le_antisymm (criterion_le V B A) ?_),
    fun h => h.maximal⟩
  rw [← (criterion_eq V B (withPrefix ι V B)).mpr (withPrefix_selected ι V B)]
  exact h _

end AHT.Spectral

open MeasureTheory AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : System S X W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α C : ℝ}
open Size

/-- Direct constructor from the original sample maximization problem. -/
def System.ofArgmax (U : System S X W) (D : Design I X W Z)
    (V A : ∀ n i : ℕ, (Fin n → Z) → Space (S.J n i) →ₗᵢ[ℝ] Space (S.k n i))
    (span : ∀ n i z, Set.range ((U.slot D n i).T z) ⊆ Set.range (V n i z))
    (maximal : ∀ n i z A', criterion (V n i z) ((U.slot D n i).B z) A' ≤
      criterion (V n i z) ((U.slot D n i).B z) (A n i z))
    (meas : ∀ n i, Measurable fun z => synth (A n i z)) : U.Selection D := fun n i =>
  ⟨V n i, A n i, span n i, fun z =>
    (maximizer_iff (includeFirst (U.le n i).le) _ _ _).mp (maximal n i z), meas n i⟩

variable [Nonempty X]

/-- Existence of an exact restricted fit for every admissible measurable frame rule. -/
theorem conditional_moment_power_exists (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D) :
    ∃ fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I,
      (∀ n i z, fit n i z ∈ restricted S T n i) ∧
      (∀ n i z, ∀ f ∈ restricted S T n i,
        (U.rule Q fit).objective i z (fit n i z) ≤ (U.rule Q fit).objective i z f) ∧
      ∃ hm : (U.rule Q fit).IsTest α, Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h Q
  exact h.original_test Q ext hs ha ha'

/-- Proposition C.1 for every admissible measurable frame rule. -/
theorem regularized_selected_fit_any (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {ν : Measure X} [IsProbabilityMeasure ν] {L : Set (X → ℝ)} {r : ℕ → ℝ}
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : SelectedPenalized (U.rule Q fit) T ν L r) : Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h Q
  let b := (h.sieves Q fit).fitConditions hs.nonempty
    (System.measurable_gram Q fit) (System.measurable_singular Q fit)
  exact NPQIV.regularized_selected_fit (h.sieves Q fit)
    (h.inputs Q ext fit) hs ha ha' hm hf b.rule.fit b.mem b.optimal

/-- Theorem 3.2 for every admissible measurable frame rule and every measurable
test based on a restricted minimizer at the selected dimensions. -/
theorem conditional_moment_power_any (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : ∀ᶠ n in Filter.atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧ ∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) ≤ (U.rule Q fit).objective i z f) :
    Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h Q
  let b := (h.sieves Q fit).fitConditions hs.nonempty
    (System.measurable_gram Q fit) (System.measurable_singular Q fit)
  exact NPQIV.exact_selected_fit (h.sieves Q fit)
    (h.inputs Q ext fit) hs ha ha' hm hf b.rule.fit b.mem b.optimal

end AHT.Raw
