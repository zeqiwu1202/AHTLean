import AHT.Common.Support.Conditions

/-! Convert the stated bracketing-number condition to the version with
bounded endpoints used by the raw procedure. This covers the power and
logarithmic cases without a separate endpoint hypothesis. -/
noncomputable section
open MeasureTheory AHT.Power AHT.LowerBound
namespace AHT.Common.Support

variable {X : Type} [MeasurableSpace X] {B τ C q : ℝ} {d : ℕ}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1} {K : Classes (Candidates X B)}
    {H : ℕ → Set (Candidates X B)} {s : AHT.Smoothness}

theorem bounded (h : Empirical.sieveEntropy (design d X B ht) K.restricted C q) :
    Regularization.BoundedEntropy (design d X B ht) K.restricted C q := by
  classical
  let D := design d X B ht
  intro ε hε h1
  obtain ⟨a,ha⟩ : ∃ a : Cover (D.eval '' K.restricted) ε, Real.log (Fintype.card a.Index) ≤
      C * (if q = 0 then Real.log (Real.exp 1 / ε) else ε ^ (-q)) := by
    unfold Empirical.sieveEntropy at h
    split at h <;> rename_i hq
    · rw [if_pos hq]; exact h ε hε h1
    rw [if_neg hq]; exact h ε hε h1
  let box : Bracket X := ⟨fun _ => -B,fun _ => B,measurable_const,measurable_const⟩
  let cut (i : a.Index) := (a.bracket i).inter box
  let valid (i : a.Index) := (cut i).lo ≤ (cut i).hi
  let zero : Bracket X := ⟨0,0,measurable_const,measurable_const⟩
  let b : Cover (D.eval '' K.restricted) ε := {
    Index := a.Index
    bracket i := if valid i then cut i else zero
    ordered i := by split <;> first | assumption | exact le_rfl
    width i := by
      split
      · exact (Bracket.inter_inside_left _ _).narrow (a.width i)
      · intro x; simpa [zero] using hε.le
    covers := by
      rintro _ ⟨φ,hφ,rfl⟩
      obtain ⟨i,hi⟩ := a.covers _ ⟨φ,hφ,rfl⟩
      have hx : box.Contains (D.eval φ) := ⟨fun x => (abs_le.mp (φ.property.2 x)).1,
        fun x => (abs_le.mp (φ.property.2 x)).2⟩
      have hu : (cut i).Contains (D.eval φ) := Bracket.inter_contains hi hx
      exact ⟨i,by rw [if_pos (show valid i from hu.1.trans hu.2)]; exact hu⟩ }
  refine ⟨b,?_,ha⟩
  intro i
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro x
  change |(if valid i then cut i else zero).lo x| ≤ _ ∧
    |(if valid i then cut i else zero).hi x| ≤ _
  by_cases hv : valid i
  · have hl : -B ≤ (cut i).lo x := (Bracket.inter_inside_right (a.bracket i) box).1 x
    have hu : (cut i).hi x ≤ B := (Bracket.inter_inside_right (a.bracket i) box).2 x
    rw [if_pos hv,abs_le,abs_le]
    exact ⟨⟨(neg_le_neg (le_abs_self _)).trans hl,((hv x).trans hu).trans (le_abs_self _)⟩,
      ⟨(neg_le_neg (le_abs_self _)).trans (hl.trans (hv x)),hu.trans (le_abs_self _)⟩⟩
  simp [hv,zero]

theorem SieveData.of_entropy (hc : 0 ≤ C)
    (he : Empirical.sieveEntropy (design d X B ht) K.restricted C s.q)
    (hs : ∀ j, 1 ≤ j → H j ⊆ K.restricted)
    (hm : ∀ j, 1 ≤ j → PointwiseMeasurable ((design d X B ht).score '' H j)) :
    SieveData d ht K H s C := ⟨hc,bounded he,hs,hm⟩

end AHT.Common.Support
