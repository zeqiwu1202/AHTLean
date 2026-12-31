import AHT.Common.Pairing.Expansion
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Prod

/-! # Infinite i.i.d. child addresses and the one-step integration rule -/

namespace AHT.Common.Pairing
noncomputable section

open MeasureTheory

abbrev Address (ι : Type) := ℕ → ι

namespace Address
variable {ι : Type}

def cons (z : ι × Address ι) : Address ι
  | 0 => z.1
  | n+1 => z.2 n

theorem continuous_cons [TopologicalSpace ι] : Continuous (cons (ι := ι)) := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_fst
  | succ n =>
    change Continuous (fun z : ι × Address ι => z.2 n)
    exact (continuous_apply _).comp continuous_snd

def tailSet (s : Finset ℕ) : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn

theorem mem_tailSet {s : Finset ℕ} {n : ℕ} : n ∈ tailSet s ↔ n+1 ∈ s :=
  Finset.mem_preimage (f := Nat.succ)

def headEvent (s : Finset ℕ) (U : ℕ → Set ι) := if 0 ∈ s then U 0 else Set.univ

theorem cons_event (s : Finset ℕ) (U : ℕ → Set ι) :
    cons ⁻¹' ((s:Set ℕ).pi U) =
      headEvent s U ×ˢ (↑(tailSet s) : Set ℕ).pi (fun n => U (n+1)) := by
  ext ⟨i,x⟩
  constructor
  · intro h
    refine ⟨?_,fun n hn => h (n+1) (mem_tailSet.mp hn)⟩
    unfold headEvent
    split
    next h0 => exact h 0 h0
    next => exact Set.mem_univ _
  · rintro ⟨h0,h⟩ (_|n) hn
    · simpa only [headEvent,if_pos (show 0 ∈ s from hn)] using h0
    · exact h n (mem_tailSet.mpr hn)

variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι]

def atom (ι : Type) [Fintype ι] [Nonempty ι] [MeasurableSpace ι] : Measure ι :=
  (PMF.uniformOfFintype ι).toMeasure

instance : IsProbabilityMeasure (atom ι) := by unfold atom; infer_instance

def law (ι : Type) [Fintype ι] [Nonempty ι] [MeasurableSpace ι] : Measure (Address ι) :=
  Measure.infinitePi (fun _ : ℕ => atom ι)

instance : IsProbabilityMeasure (law ι) := by unfold law; infer_instance

theorem event_product (s : Finset ℕ) (U : ℕ → Set ι) :
    (atom ι) (headEvent s U) * (∏ n ∈ tailSet s, atom ι (U (n+1))) =
      ∏ n ∈ s, atom ι (U n) := by
  have ht : ∏ n ∈ tailSet s, atom ι (U (n+1)) =
      ∏ n ∈ s.erase 0, atom ι (U n) := by
    refine Finset.prod_bij (fun n _ => n+1) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun _ hn => Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _,mem_tailSet.mp hn⟩
    · exact fun _ _ _ _ h => Nat.succ.inj h
    · rintro (_|n) hn
      · simp at hn
      · exact ⟨n,mem_tailSet.mpr (Finset.mem_erase.mp hn).2,rfl⟩
  rw [ht,headEvent]
  split
  next h => exact Finset.mul_prod_erase s (fun n => atom ι (U n)) h
  next h => rw [Finset.erase_eq_of_notMem h,measure_univ,one_mul]

theorem law_cons : ((atom ι).prod (law ι)).map cons = law ι := by
  have hm : Measurable (cons (ι := ι)) := by
    refine measurable_pi_lambda _ fun n => ?_
    cases n with
    | zero => exact measurable_fst
    | succ n =>
      change Measurable (fun z : ι × Address ι => z.2 n)
      exact (measurable_pi_apply n).comp measurable_snd
  refine Measure.eq_infinitePi _ ?_
  intro s U hu
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _)
    (fun n _ => hu n)),cons_event,Measure.prod_prod]
  rw [law,Measure.infinitePi_pi _ (fun n _ => hu (n+1))]
  exact event_product s U

variable [MeasurableSingletonClass ι]

theorem integral_atom (f : ι → ℝ) : (∫ x, f x ∂atom ι) =
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i := by
  rw [integral_fintype (Integrable.of_finite (f := f) (μ := atom ι)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Measure.real,atom,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

variable [TopologicalSpace ι] [DiscreteTopology ι]

theorem integral_cons {f : Address ι → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂law ι) = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, ∫ y, f (cons (i,y)) ∂law ι := by
  have hi : Integrable (fun z => f (cons z)) ((atom ι).prod (law ι)) :=
    (hf.comp continuous_cons).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  conv_lhs =>
    rw [← law_cons,integral_map continuous_cons.aemeasurable hf.aestronglyMeasurable,
      integral_prod _ hi,integral_atom]

end Address
end
end AHT.Common.Pairing
