import AHT.Main.ConditionalMoment

/-! Exact minimization on the observed RES grid. Extending by empirical
minimizers at the other indices preserves the rejection event for every
sample and every nominal level. -/
noncomputable section
open MeasureTheory Filter
namespace AHT.NPQIV
open Regularization

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {A : Rule S D} {T : ℕ → Set I} {ν : Measure X} {L : Set (X → ℝ)} {r : ℕ → ℝ}
  {H : Classes I} {s : Smoothness} {α : ℝ}

/-- No fit properties are imposed outside the data-dependent grid. -/
structure SelectedPenalized (A : Rule S D) (T : ℕ → Set I) (ν : Measure X)
    (L : Set (X → ℝ)) (r : ℕ → ℝ) : Prop where
  zero : 0 ∈ L
  tuning : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n
  feasible : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n (A.singular n z),
    A.fit n i z ∈ restricted S T n i
  minimize : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n (A.singular n z),
    0 < dispersion (D.Y ∘ z) → ∀ f ∈ restricted S T n i,
      A.objective i z (A.fit n i z) + r n * penalty ν L D z (A.fit n i z) ≤
      A.objective i z f + r n * penalty ν L D z f

theorem Penalized.selected (h : Penalized A T ν L r) : SelectedPenalized A T ν L r := by
  exact ⟨h.zero,h.tuning,h.feasible.mono (fun _ hn z i _ => hn i z),
    h.minimize.mono (fun _ hn z i _ => hn i z)⟩

namespace Rule

def extendFit (A : Rule S D) (g : ∀ n : ℕ, ℕ → (Fin n → Z) → I) : Rule S D :=
  { A with fit := fun n i z => if i ∈ S.slots n (A.singular n z) then A.fit n i z else g n i z }

variable (g : ∀ n : ℕ, ℕ → (Fin n → Z) → I)

theorem extended_rejection (A : Rule S D) (α : ℝ) (n : ℕ) :
    (A.extendFit g).rejection α n = A.rejection α n := by
  ext z
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨i,hi,?_⟩
    have he : (A.extendFit g).fit n i z = A.fit n i z := if_pos hi
    rw [he] at h
    exact h
  · rintro ⟨i,hi,h⟩
    refine ⟨i,hi,?_⟩
    have he : (A.extendFit g).fit n i z = A.fit n i z := if_pos hi
    rw [he]
    exact h

theorem extended_isTest (hm : A.IsTest α) : (A.extendFit g).IsTest α := by
  intro n
  rw [extended_rejection]
  exact hm n

theorem extended_test (hm : A.IsTest α) :
    (A.extendFit g).test (extended_isTest g hm) = A.test hm := by
  have he {m : ℕ} {a b : Set (Fin m → Z)} (ha : MeasurableSet a) (hb : MeasurableSet b)
      (e : a = b) : Test.event a ha = Test.event b hb := by subst b; rfl
  funext n
  exact he _ _ (extended_rejection g A α n)

end Rule

theorem SelectedPenalized.extend (h : SelectedPenalized A T ν L r)
    (g : ∀ n : ℕ, ℕ → (Fin n → Z) → I)
    (hg : ∀ n i z, g n i z ∈ restricted S T n i)
    (ho : ∀ n i z, ∀ f ∈ restricted S T n i, A.objective i z (g n i z) ≤ A.objective i z f) :
    FitComparison (A.extendFit g) T ν L r := by
  refine ⟨h.zero,h.tuning,?_,0,le_rfl,?_⟩
  · filter_upwards [h.feasible] with n hn
    intro i z
    change (if i ∈ S.slots n (A.singular n z) then A.fit n i z else g n i z) ∈ _
    split
    · exact hn z i ‹_›
    · exact hg n i z
  · obtain ⟨_,_,ht⟩ := h.tuning
    simp only [zero_div, add_zero]
    filter_upwards [h.minimize,ht] with n hn ht'
    intro i z hz f hf
    change A.objective i z (if i ∈ S.slots n (A.singular n z) then A.fit n i z else g n i z) ≤
      A.objective i z f + r n * penalty ν L D z f
    split
    · exact (le_add_of_nonneg_right (mul_nonneg ht'.1 (penalty_nonneg ..))).trans
        (hn z i ‹_› hz f hf)
    · exact (ho n i z f hf).trans (le_add_of_nonneg_right (mul_nonneg ht'.1 (penalty_nonneg ..)))

theorem Guarantees.of_extension (g : ∀ n : ℕ, ℕ → (Fin n → Z) → I) (hm : A.IsTest α)
    (h : Guarantees D H law s (Rule.extended_isTest g hm)) :
    Guarantees D H law s hm := by
  unfold Guarantees at h
  rw [Rule.extended_test] at h
  exact h

variable {G : RES.Family S (fun p => (law p : Measure Z))}
  {R : Coordinates A G} {b C : ℝ}

/-- Given any fallback minimizer of the unpenalized objective, construct
the proof on all dimensions and transfer it back to the given test. -/
theorem regularized_selected_fit [Nonempty X] (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α) [IsProbabilityMeasure ν]
    (fit : SelectedPenalized A T ν L r)
    (g : ∀ n : ℕ, ℕ → (Fin n → Z) → I)
    (hg : ∀ n i z, g n i z ∈ restricted S T n i)
    (ho : ∀ n i z, ∀ f ∈ restricted S T n i, A.objective i z (g n i z) ≤ A.objective i z f) :
    Guarantees D H law s hm := by
  let R' : Coordinates (A.extendFit g) G :=
    ⟨R.basis,R.measurable,R.same,R.envelope,R.singular,R.convert⟩
  let h' : Sieves R' H T s :=
    ⟨h.B,h.M,h.b,h.c,h.C,h.hB,h.hM,h.hb,h.hc,h.hC,h.hw,h.F,h.entropy,h.subset,
      h.measurable,h.retained,h.approximation⟩
  have ext' : Inputs h' b := ⟨ext.power,ext.process,ext.tails,ext.dobler⟩
  exact Guarantees.of_extension g hm (fit_comparison h' ext' hs ha ha'
    (Rule.extended_isTest g hm) (fit.extend g hg ho))

/-- Extend a restricted fit by exact minimizers off the selected grid.
The extended rule gives the same rejection decision on every sample. -/
theorem exact_selected_fit [Nonempty X] (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α)
    (fit : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n (A.singular n z),
      A.fit n i z ∈ restricted S T n i ∧ ∀ f ∈ restricted S T n i,
      A.objective i z (A.fit n i z) ≤ A.objective i z f)
    (g : ∀ n : ℕ, ℕ → (Fin n → Z) → I)
    (hg : ∀ n i z, g n i z ∈ restricted S T n i)
    (ho : ∀ n i z, ∀ f ∈ restricted S T n i, A.objective i z (g n i z) ≤ A.objective i z f) :
    Guarantees D H law s hm := by
  let R' : Coordinates (A.extendFit g) G :=
    ⟨R.basis,R.measurable,R.same,R.envelope,R.singular,R.convert⟩
  let h' : Sieves R' H T s :=
    ⟨h.B,h.M,h.b,h.c,h.C,h.hB,h.hM,h.hb,h.hc,h.hC,h.hw,h.F,h.entropy,h.subset,
      h.measurable,h.retained,h.approximation⟩
  have ext' : Inputs h' b := ⟨ext.power,ext.process,ext.tails,ext.dobler⟩
  apply Guarantees.of_extension g hm
  apply conditional_moment_power h' ext' hs ha ha' (Rule.extended_isTest g hm)
  constructor
  · filter_upwards [fit] with n hn
    intro i z
    simp only [Rule.extendFit]
    split
    · exact (hn z i ‹_›).1
    · exact hg n i z
  · filter_upwards [fit] with n hn
    intro i z f hf
    simp only [Rule.extendFit]
    split
    · exact (hn z i ‹_›).2 f hf
    · exact ho n i z f hf

end AHT.NPQIV
