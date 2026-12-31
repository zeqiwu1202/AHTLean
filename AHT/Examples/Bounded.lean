import AHT.Computation.Penalty
import AHT.Examples.Entropy

/-! # Connecting the examples to the entropy input of the upper theorem -/

open AHT.Power AHT.Regularization Real
noncomputable section
namespace AHT.Examples.Entropy

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {H : Set I} {D : Design I X W Z} {C q : ℝ}

/-- Replace unused labels by [0,0]. Every used bracket is bounded since
it contains a bounded function and has finite uniform width. No uniform
bound across class members is required in this step. -/
theorem bounded_of_entropy (hf : ∀ i ∈ H, ∃ b : ℝ, ∀ x, |D.eval i x| ≤ b)
    (hq : 0 < q) (he : entropy (D.eval '' H) C q) : BoundedEntropy D H C q := by
  classical
  intro ε hε h1
  obtain ⟨c,hc⟩ := he ε hε h1
  let used := fun k => ∃ i ∈ H, (c.bracket k).Contains (D.eval i)
  let zero : Bracket X := ⟨0,0,measurable_const,measurable_const⟩
  let b := fun k => if used k then c.bracket k else zero
  let d : Cover (D.eval '' H) ε := {
    Index := c.Index
    bracket := b
    ordered := by
      intro k
      by_cases h : used k
      · simpa only [b,if_pos h] using c.ordered k
      simp only [b,if_neg h,zero,le_refl]
    width := by
      intro k x
      by_cases h : used k
      · simpa only [b,if_pos h] using c.width k x
      simpa only [b,if_neg h,zero,sub_self] using hε.le
    covers := by
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨k,hk⟩ := c.covers _ ⟨i,hi,rfl⟩
      have hu : used k := ⟨i,hi,hk⟩
      exact ⟨k,by simpa only [b,if_pos hu] using hk⟩ }
  refine ⟨d,?_,by rw [if_neg hq.ne']; exact hc⟩
  intro k
  by_cases h : used k
  · obtain ⟨i,hi,hk⟩ := h
    have hu : used k := ⟨i,hi,hk⟩
    obtain ⟨M,hM⟩ := hf i hi
    refine ⟨|M|+1,by positivity,fun x => ?_⟩
    have hx := abs_le.mp ((hM x).trans (le_abs_self M))
    simp only [d,b,if_pos hu,abs_le]
    constructor <;> constructor <;> linarith [c.width k x,hk.1 x,hk.2 x]
  exact ⟨0,le_rfl,fun x => by simp [d,b,h,zero]⟩

theorem bounded_from_class {F : Set (X → ℝ)} (hsub : D.eval '' H ⊆ F)
    (hf : ∀ f ∈ F, ∃ b : ℝ, ∀ x, |f x| ≤ b)
    (hq : 0 < q) (he : entropy F C q) : BoundedEntropy D H C q :=
  bounded_of_entropy (fun i hi => hf (D.eval i) (hsub ⟨i,hi,rfl⟩)) hq (entropy_mono he hsub)

end AHT.Examples.Entropy
