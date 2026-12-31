import AHT.Main.Null

/-! Theorem 3.2(i) and Proposition C.1 use one size argument. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace AHT.NPQIV
open Size Regularization

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {G : RES.Family S (fun p => (law p : Measure Z))} {A : Rule S D}
  {R : Coordinates A G} {H : Classes I} {T : ℕ → Set I} {s : Smoothness}
  {α b C : ℝ} {ν : Measure X} {L : Set (X → ℝ)} {r : ℕ → ℝ}

/-- The sample rule only needs a minimizer where the criterion is defined.
A feasible version on remaining samples is allowed. -/
structure Penalized (A : Rule S D) (T : ℕ → Set I) (ν : Measure X) (L : Set (X → ℝ))
    (r : ℕ → ℝ) : Prop where
  zero : 0 ∈ L
  tuning : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n
  feasible : Feasible A T
  minimize : ∀ᶠ n in atTop, ∀ i z, 0 < dispersion (D.Y ∘ z) → ∀ f ∈ restricted S T n i,
    A.objective i z (A.fit n i z) + r n * penalty ν L D z (A.fit n i z) ≤
    A.objective i z f + r n * penalty ν L D z f

def Minimizer (A : Rule S D) (T : ℕ → Set I) := Feasible A T ∧
  ∀ᶠ n in atTop, ∀ i z, ∀ f ∈ restricted S T n i, A.objective i z (A.fit n i z) ≤
    A.objective i z f

theorem Minimizer.zero (h : Minimizer A T) (ν : Measure X) :
    Penalized A T ν {0} (fun _ => 0) := by
  refine ⟨rfl, ⟨0, le_rfl, Eventually.of_forall (by simp)⟩, h.1, ?_⟩
  filter_upwards [h.2] with n hn
  intro i z _ f hf
  simpa using hn i z f hf

/-- A bound on the unpenalized objective by each penalized competitor.
This condition permits different minimization rules outside the scan. -/
structure FitComparison (A : Rule S D) (T : ℕ → Set I) (ν : Measure X) (L : Set (X → ℝ))
    (r : ℕ → ℝ) : Prop where
  zero : 0 ∈ L
  tuning : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n
  feasible : Feasible A T
  compare : ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ n in atTop, ∀ i z, 0 < dispersion (D.Y ∘ z) → ∀ f ∈ restricted S T n i,
    A.objective i z (A.fit n i z) ≤ A.objective i z f + r n * penalty ν L D z f + a/n

theorem Penalized.comparison (h : Penalized A T ν L r) : FitComparison A T ν L r := by
  obtain ⟨_,_,ht⟩ := h.tuning
  refine ⟨h.zero,h.tuning,h.feasible,0,le_rfl,?_⟩
  simp only [zero_div, add_zero]
  filter_upwards [h.minimize,ht] with n hn ht'
  intro i z hz f hf
  exact (le_add_of_nonneg_right (mul_nonneg ht'.1 (penalty_nonneg ..))).trans (hn i z hz f hf)

theorem FitComparison.null_fit (h : FitComparison A T ν L r) (R : Coordinates A G) (H : Classes I) :
    RegularizedFit (R.nullData H) ν L r T := by
  refine ⟨h.tuning, ?_, ?_⟩
  · filter_upwards [h.feasible] with n hn
    exact fun _ i _ z => hn i z
  · obtain ⟨a,ha,hcmp⟩ := h.compare
    refine ⟨a,ha,?_⟩
    filter_upwards [hcmp] with n hn
    intro p i _ z hz f hf
    rw [R.objective_eq,R.objective_eq]
    exact hn i z hz f hf

theorem Penalized.null_fit (h : Penalized A T ν L r) (R : Coordinates A G) (H : Classes I) :
    RegularizedFit (R.nullData H) ν L r T :=
  h.comparison.null_fit R H

/-- The two numerical distributional inputs for size and the empirical
process and matrix inequalities used throughout the upper theorem. -/
structure Inputs (h : Sieves R H T s) (b : ℝ) : Prop where
  power : Power.Inputs D G s
  process : NullData.Process Z s.q h.B h.M
  tails : Tails b
  dobler : (R.nullData H).ExternalDobler

namespace Sieves
variable (h : Sieves R H T s)

theorem smooth (ext : Inputs h b) : (R.nullData H).SmoothClass T := by
  refine Or.inr ⟨H.restricted, s.q, h.B, h.M, s.hq, s.upper, h.hB.le, h.hM,
    fun p => ⟨h.F p.val⟩, h.entropy.entropy,
    fun k hk => ⟨h.subset k hk,h.measurable k hk⟩, ?_, ext.process⟩
  refine ⟨h.b,h.c,h.C,s.w,h.hb,h.hc,h.hC,by linarith [s.hw],Eventually.of_forall ?_⟩
  intro n p i _
  exact ⟨h.retained n i,fun f hf => h.approximation n p.val i f
    (h.subset _ (index_pos S n i) hf)⟩

theorem size_of_comparison [IsProbabilityMeasure ν] (ext : Inputs h b)
    (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (hm : A.IsTest α) (fit : FitComparison A T ν L r) :
    limsup (fun n => (Power.experiment D H law).size (A.test hm n)) atTop ≤ α := by
  by_cases he : (null D H law).Nonempty
  · haveI : Nonempty (null D H law) := he.to_subtype
    simp_rw [R.size_eq H hm]
    exact regularized_size (R.nullData H) ν L r (fun p => h.F p.val)
      h.hB fit.zero h.entropy h.subset (fit.null_fit R H) hs (h.smooth ext)
      ext.power.tropp ext.tails ext.dobler ha (R.rejection_meas H hm)
  · have he' : (Power.experiment D H law).null = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    simpa [Problem.size,he'] using ha.le

theorem size [IsProbabilityMeasure ν] (ext : Inputs h b)
    (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (hm : A.IsTest α) (fit : Penalized A T ν L r) :
    limsup (fun n => (Power.experiment D H law).size (A.test hm n)) atTop ≤ α :=
  h.size_of_comparison ext hs ha hm fit.comparison

end Sieves
end AHT.NPQIV
