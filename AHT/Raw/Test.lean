import AHT.Raw.Span

/-! The test on raw data. The same sample rule is used across all null and
alternative laws. The approximation hypothesis refers to the original b^r. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
variable {U : System S X W} {G : PopulationData U D law} {H : Classes I}
    {T : ℕ → Set I} {s : Smoothness} {α b C : ℝ}

structure Conditions (G : PopulationData U D law) (H : Classes I)
    (T : ℕ → Set I) (s : Smoothness) where
  B : ℝ
  M : ℝ
  b : ℝ
  c : ℝ
  C : ℝ
  hB : 0 < B
  hM : 0 ≤ M
  hb : 0 < b
  hc : 0 < c
  hC : 0 ≤ C
  hw : 3/4 + S.a < s.w
  density : ∀ p, D.ConditionalDensity (law p : Measure Z) B
  entropy : Regularization.BoundedEntropy D H.restricted M s.q
  subset : ∀ k, 1 ≤ k → T k ⊆ H.restricted
  measurable : ∀ k, 1 ≤ k → Power.PointwiseMeasurable (D.score '' T k)
  retained : ∀ n i, b * S.J n i ≤ U.r (S.J n i)
  approximation : ∀ n p i, ∀ f ∈ H.restricted,
    c * ‖D.moment (law p : Measure Z) f‖ - C * (U.r (S.J n i) : ℝ)^(-s.w) ≤
      ‖(spanOf (G.square n p i)).starProjection (D.moment (law p : Measure Z) f)‖

namespace Conditions
variable (h : Conditions G H T s) (Q : U.Selection D)

def sieves (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) : Sieves (G.coordinates Q fit) H T s where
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
  F := h.density
  entropy := h.entropy
  subset := h.subset
  measurable := h.measurable
  retained := h.retained
  approximation := by
    intro n p i f hf
    simp only [G.space_eq Q fit]
    exact h.approximation n p i f hf

abbrev initial (H : Classes I) : ∀ n : ℕ, ℕ → (Fin n → Z) → I :=
  fun _ _ _ => H.inhabited.choose

def Literature (b : ℝ) := Inputs (h.sieves Q (initial H)) b

theorem inputs (ext : h.Literature Q b) (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) :
    Inputs (h.sieves Q fit) b := ⟨ext.power,ext.process,ext.tails,ext.dobler⟩

variable [Nonempty X]

theorem original_test (ext : h.Literature Q b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C) (ha : 0 < α) (ha' : α < 1) :
    ∃ fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I,
      (∀ n i z, fit n i z ∈ restricted S T n i) ∧
      (∀ n i z, ∀ f ∈ restricted S T n i,
        (U.rule Q fit).objective i z (fit n i z) ≤ (U.rule Q fit).objective i z f) ∧
      ∃ hm : (U.rule Q fit).IsTest α, Guarantees D H law s hm := by
  let a := (h.sieves Q (initial H)).fitConditions hs.nonempty
    (System.measurable_gram Q _) (System.measurable_singular Q _)
  exact ⟨a.rule.fit,a.mem,a.optimal,a.isTest α,
    conditional_moment_power (a.sieves (h.sieves Q _)) (a.inputs _ ext)
      hs ha ha' (a.isTest α) a.minimizer⟩

theorem regularized_test (ext : h.Literature Q b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C) (ha : 0 < α) (ha' : α < 1)
    {ν : Measure X} [IsProbabilityMeasure ν] {L : Set (X → ℝ)} {r : ℕ → ℝ}
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : Penalized (U.rule Q fit) T ν L r) : Guarantees D H law s hm :=
  regularized_restricted_fit (h.sieves Q fit) (h.inputs Q ext fit) hs ha ha' hm hf

end Conditions
end AHT.Raw
