import AHT.Size.Empirical
import AHT.Main.Upper

/-! # Projecting the extension back to the observable adaptive test -/

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace AHT.Size

open Coupling

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}

def original (ω : Space Z n) : Fin n → Z := fun i => (ω i).1

theorem preserve (P : Measure Z) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving original (extension P n) (Measure.pi (fun _ : Fin n => P)) := by
  refine ⟨measurable_pi_lambda _ (fun i => (measurable_pi_apply i).fst), ?_⟩
  have he : (P.prod uniform).map Prod.fst = P := measurePreserving_fst.map_eq
  have ht := Measure.pi_map_pi (μ := fun _ : Fin n => P.prod uniform)
    (f := fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)
  simp_rw [he] at ht
  exact ht

/-- This link concerns observables, so there is no restriction on how the
auxiliary variables enter the coupling and the oracle. -/
structure Observable (A : Adaptive Z) (g : Grid) (r : Row H X W Z n) (α : ℝ) : Prop where
  selected : ∀ ω i, r.selected ω i ↔ original ω ∈ A.selected n i
  critical : ∀ ω i, r.selected ω i →
    (g.law n i).critical (α / r.jhat ω) = A.critical n i (original ω)
  fitted : ∀ ω i, r.selected ω i →
    stat r.D (r.slot i).z ((r.slot i).fit ω) ((r.slot i).B ω) (g.law n i).s ω =
      A.stat n i (original ω) (A.fit n i (original ω))

theorem Observable.rejection {A : Adaptive Z} {g : Grid} {r : Row H X W Z n} {α : ℝ}
    (h : Observable A g r α) :
    (r.experiment g).rejectionProb g n α =
      (Measure.pi fun _ : Fin n => r.P).real (A.rejection n) := by
  have he : (r.experiment g).reject g n α = original ⁻¹' A.rejection n := by
    ext ω
    constructor
    · rintro ⟨i, hi, he⟩
      refine ⟨i, (h.selected _ _).mp hi, ?_⟩
      rw [← h.critical _ _ hi, ← h.fitted _ _ hi]
      exact he
    · rintro ⟨i, hi, he⟩
      have hx := (h.selected ω i).mpr hi
      rw [← h.critical _ _ hx, ← h.fitted _ _ hx] at he
      exact ⟨i, hx, he⟩
  rw [Experiment.rejectionProb, he]
  exact congrArg ENNReal.toReal ((preserve r.P n).measure_preimage (A.rejection_meas n).nullMeasurableSet)

/-- Uniform size of the adaptive test on the original iid sample. -/
theorem adaptive_size (A : Adaptive Z) (M : Problem ι Z) [Nonempty M.null]
    (S : RES.Scan M.null) (m : ℕ) (R : ∀ n, M.null → Row H X W Z n)
    {b α : ℝ} (hα : 0 < α) (tail : Tails b)
    (dobler : ∀ p : ℕ → M.null, Scan.Array.Dobler S m p (fun n => R n (p n)))
    (design : ∀ p : ℕ → M.null, Scan.Prepared S m p (fun n => R n (p n)))
    (law : ∀ n p, (R n p).P = (M.law p.val : Measure Z))
    (link : ∀ n p, Observable A (Scan.grid S m p) (R n p) α) :
    limsup (fun n => M.size (A.test n)) atTop ≤ α := by
  refine A.size_reduction M (fun n a => (R n a).experiment (Scan.grid S m a))
    (Scan.grid S m) hα (fun p => ((design p).conditions tail (dobler p)).toInputs) ?_
  intro n p
  rw [(link n p).rejection, law]
  rfl

end AHT.Size
