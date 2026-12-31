import AHT.External.Empirical
import Mathlib.Probability.ConditionalProbability
import Mathlib.Data.Finset.Sort

/-! Conditioning i.i.d. observations on an exact set of selected
indices. The output takes the selected observations in increasing order. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace AHT.Selection
open Empirical
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ}

theorem cond_rectangle {S : Fin n → Set Ω} (hs : ∀ i, MeasurableSet (S i)) :
    cond (iid μ n) (univ.pi S) = Measure.pi (fun i => cond μ (S i)) := by
  apply Eq.symm
  apply Measure.pi_eq
  intro t _
  unfold iid
  rw [cond_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi,
    Measure.pi_pi, ENNReal.prod_inv_distrib (by
      intro i _ j _ _
      exact Or.inr (measure_ne_top _ _)), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (cond_apply (hs i) _ _).symm

def choices (E : Set Ω) (s : Finset (Fin n)) (i : Fin n) : Set Ω :=
  if i ∈ s then E else Eᶜ

def pattern (E : Set Ω) (s : Finset (Fin n)) := univ.pi (choices E s)

variable {E : Set Ω} (s : Finset (Fin n))

theorem choices_meas (h : MeasurableSet E) (i : Fin n) : MeasurableSet (choices E s i) := by
  unfold choices
  split <;> simp [h]

theorem pattern_meas (h : MeasurableSet E) : MeasurableSet (pattern E s) :=
  MeasurableSet.univ_pi (choices_meas s h)

omit [MeasurableSpace Ω] in
theorem mem_pattern (x : Fin n → Ω) :
    x ∈ pattern E s ↔ ∀ i, x i ∈ E ↔ i ∈ s := by
  simp only [pattern, Set.mem_univ_pi, choices]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

def order : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
def extract (x : Fin n → Ω) (j : Fin s.card) := x (order s j)

theorem choices_ne_zero (hp : iid μ n (pattern E s) ≠ 0) (i : Fin n) :
    μ (choices E s i) ≠ 0 := by
  rw [pattern, iid, Measure.pi_pi] at hp
  exact fun hz => hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem extract_law (hE : MeasurableSet E) (hp : iid μ n (pattern E s) ≠ 0) :
    MeasurePreserving (extract (Ω := Ω) s) (cond (iid μ n) (pattern E s))
      (iid (cond μ E) s.card) := by
  let ν := fun i => cond μ (choices E s i)
  haveI hprob (i : Fin n) : IsProbabilityMeasure (ν i) :=
    cond_isProbabilityMeasure (choices_ne_zero μ s hp i)
  have he : (fun i : s => ν i) = fun _ : s => cond μ E := by
    funext i
    simp [ν, choices, i.property]
  letI : Fintype (↥s) := Subtype.fintype (fun i => i ∈ s)
  have hsub : MeasurePreserving (fun x : Fin n → Ω => fun i : s => x i)
      (Measure.pi ν) (Measure.pi fun i : s => ν i) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd ν (fun i => i ∈ s))
  have hre := (measurePreserving_piCongrLeft (fun i : s => ν i) (order s)).symm
  have htot := hre.comp hsub
  have hν : (fun j : Fin s.card => ν (order s j)) = fun _ => cond μ E :=
    funext fun j => congrFun he (order s j)
  rw [pattern, cond_rectangle μ (choices_meas s hE), iid, ← hν]
  exact htot

end AHT.Selection
