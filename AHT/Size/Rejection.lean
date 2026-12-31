import AHT.Size.Grid
import Mathlib.MeasureTheory.Measure.Real

/-!
# Size control by random-grid localization and marginal approximation

A sample is taken on the common extended probability space in Lemma B.11.
No independence between grid points, the random index and the data, or the
oracle and the feasible statistic is imposed.
-/

open Filter Real MeasureTheory Set
open scoped Topology
noncomputable section

namespace AHT.Size
universe u

structure Experiment where
  Ω : Type u
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  jhat : Ω → ℕ
  selected : Ω → ℕ → Prop
  below : ∀ ω i, selected ω i → i < jhat ω
  feasible : ℕ → Ω → ℝ
  star : ℕ → Ω → ℝ
  oracle : ℕ → Ω → ℝ
  oracle_meas : ∀ i t, MeasurableSet {ω | oracle i ω ≤ t}

attribute [instance] Experiment.m Experiment.prob

namespace Experiment
variable (E : Experiment) (G : Grid) (n : ℕ)

def reject (α : ℝ) : Set E.Ω :=
  {ω | ∃ i, E.selected ω i ∧ (G.law n i).critical (α / E.jhat ω) < E.feasible i ω}

def outside : Set E.Ω :=
  {ω | ¬ (G.minus n ≤ E.jhat ω ∧ E.jhat ω ≤ G.plus n)}

def excess (η : ℝ) : Set E.Ω :=
  {ω | ∃ i ∈ G.slots n, η < E.feasible i ω - E.star i ω}

def coupled : Prop :=
  ∀ i ∈ G.slots n, ∀ t : ℝ,
    E.P.real {ω | t < E.star i ω} = E.P.real {ω | t < E.oracle i ω}

def marginal (err : ℕ → ℝ) : Prop :=
  ∀ i ∈ G.slots n, ∀ t : ℝ,
    |E.P.real {ω | E.oracle i ω ≤ t} - (1 - (G.law n i).tail t)| ≤ err i

variable {G n}

/-- The samplewise implication on the good event. -/
theorem reject_subset {α η : ℝ} (r : G.Ready n α η) (hα : 0 < α) :
    E.reject G n α ⊆
      (⋃ i ∈ G.slots n, {ω | (G.law n i).critical (α / G.minus n) - η < E.star i ω})
      ∪ E.outside G n ∪ E.excess G n η := by
  rintro ω ⟨i, hi, hr⟩
  by_cases he : ω ∈ E.excess G n η
  · exact Or.inr he
  left
  by_cases ho : ω ∈ E.outside G n
  · exact Or.inr ho
  left
  have h := not_not.mp (show ¬¬(G.minus n ≤ E.jhat ω ∧ E.jhat ω ≤ G.plus n) from ho)
  have hs : i ∈ G.slots n := Grid.mem_slots.mpr ((E.below ω i hi).le.trans h.2)
  have hm : (G.minus n : ℝ) ≤ E.jhat ω := Nat.cast_le.mpr h.1
  have hc := (G.law n i).critical_antitone (div_pos hα (r.minus_pos.trans_le hm))
    (show α / G.minus n < 1 by linarith [r.small, exp_pos (-1)])
    (div_le_div_of_nonneg_left hα.le r.minus_pos hm)
  have hw : E.feasible i ω - E.star i ω ≤ η := le_of_not_gt (fun hz => he ⟨i, hs, hz⟩)
  exact mem_iUnion₂.mpr ⟨i, hs, show (G.law n i).critical (α / G.minus n) - η < E.star i ω
    by linarith⟩

theorem marginal_tail {err : ℕ → ℝ} (hc : E.coupled G n) (he : E.marginal G n err)
    {i : ℕ} (hi : i ∈ G.slots n) (t : ℝ) :
    E.P.real {ω | t < E.star i ω} ≤ (G.law n i).tail t + err i := by
  have hset : {ω | t < E.oracle i ω} = {ω | E.oracle i ω ≤ t}ᶜ := by
    ext ω
    simp
  rw [hc i hi t, hset, probReal_compl_eq_one_sub (E.oracle_meas i t)]
  linarith [(abs_le.mp (he i hi t)).1]

/-- The explicit pre-limit inequality in Theorem 3.2(i). Each of the three
probabilistic error terms appears separately. -/
theorem finite_size {α η : ℝ} {err : ℕ → ℝ}
    (r : G.Ready n α η) (hα : 0 < α) (hη : 0 ≤ η)
    (hc : E.coupled G n) (he : E.marginal G n err) :
    E.P.real (E.reject G n α) ≤
      α * G.ratio n * (1 + 2 * exp 20 * (η * scale n)) + (∑ i ∈ G.slots n, err i)
      + E.P.real (E.outside G n) + E.P.real (E.excess G n η) := by
  let a := α / G.minus n
  let t := fun i => (G.law n i).critical a - η
  let A := fun i => {ω | t i < E.star i ω}
  have h (i : ℕ) (hi : i ∈ G.slots n) :
      E.P.real (A i) ≤ a * (1 + 2 * exp 20 * (η * scale n)) + err i := by
    have hs := (G.law n i).shifted (r.lm i hi) (r.scale_ge.trans (r.deg i hi))
      (by linarith [r.scale_ge]) (r.deg i hi) (div_pos hα r.minus_pos) r.small r.log_le hη r.width
    exact (E.marginal_tail hc he hi (t i)).trans (add_le_add_left hs _)
  refine (measureReal_mono (μ := E.P) (E.reject_subset r hα)).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add_left ?_ _)
  refine (measureReal_union_le _ _).trans (add_le_add_left ?_ _)
  refine (measureReal_biUnion_finset_le (G.slots n) A).trans ?_
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Grid.slots, Finset.card_range, nsmul_eq_mul,
    Grid.ratio, Nat.cast_add, Nat.cast_one]
  unfold a
  ring


def rejectionProb (G : Grid) (n : ℕ) (α : ℝ) : ℝ :=
  E.P.real (E.reject G n α)

theorem rejectionProb_le_one (α : ℝ) : E.rejectionProb G n α ≤ 1 :=
  (measureReal_mono (μ := E.P) (subset_univ (E.reject G n α))).trans probReal_univ.le

end Experiment

/-- Precisely the upstream results needed for the last proof in the size
argument. These remain hypotheses when using the theorem in isolation. -/
structure Inputs (E : ℕ → Experiment.{u}) (G : Grid) : Prop where
  growth : G.Growth
  buffer : G.Buffer
  localized : Tendsto (fun n => (E n).P.real ((E n).outside G n)) atTop (𝓝 0)
  oracleLaw : ∀ᶠ n in atTop, (E n).coupled G n
  comparison : Tendsto (fun n => (E n).P.real ((E n).excess G n (shift n))) atTop (𝓝 0)
  approximation : ∃ err : ℕ → ℕ → ℝ, (∀ᶠ n in atTop, (E n).marginal G n (err n)) ∧
    Tendsto (fun n => ∑ i ∈ G.slots n, err n i) atTop (𝓝 0)

theorem size_along {E : ℕ → Experiment.{u}} {G : Grid} (h : Inputs E G)
    {α y : ℝ} (hα : 0 < α) (hy : α < y) :
    ∀ᶠ n in atTop, (E n).rejectionProb G n α < y := by
  obtain ⟨err, hm, he⟩ := h.approximation
  have hz := (((((tendsto_const_nhds (x := α)).mul (Grid.ratio_one h.growth h.buffer)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := 2 * exp 20)).mul shift_small))).add he).add
      h.localized).add h.comparison
  simp only [mul_zero, add_zero, mul_one] at hz
  filter_upwards [Grid.ready h.growth h.buffer hα shift_small, hm, h.oracleLaw,
    logLogN.eventually (eventually_ge_atTop 0), hz.eventually (gt_mem_nhds hy)] with
    n hr hm' hc hl ht
  exact lt_of_le_of_lt ((E n).finite_size hr hα (rpow_nonneg hl _) hc hm') ht

/-- A triangular array of laws can depend on sample size. This construction
takes the grid at the current sample size from the corresponding law. -/
def along {ι : Type*} (G : ι → Grid) (p : ℕ → ι) : Grid where
  plus := fun n => (G (p n)).plus n
  minus := fun n => (G (p n)).minus n
  law := fun n => (G (p n)).law n

private theorem diagonal {ι : Type*} [Nonempty ι] {P : ℕ → ι → Prop}
    (h : ∀ p : ℕ → ι, ∀ᶠ n in atTop, P n (p n)) : ∀ᶠ n in atTop, ∀ i, P n i := by
  classical
  have he (n : ℕ) : ∃ i, P n i → ∀ j, P n j := by
    by_cases hf : ∀ j, P n j
    · exact ⟨Classical.arbitrary ι, fun _ => hf⟩
    push Not at hf
    obtain ⟨j, hj⟩ := hf
    exact ⟨j, fun h' => False.elim (hj h')⟩
  obtain ⟨p, hp⟩ := Classical.skolem.mp he
  exact (h p).mono hp

/-- The uniform limsup in Theorem 3.2(i) from B.1, B.2, B.3(ii), B.11 and
B.12 along every sequence of null laws. The supremum is inside the limsup. -/
theorem size_uniform {ι : Type*} [Nonempty ι] (E : ℕ → ι → Experiment.{u}) (G : ι → Grid)
    (h : ∀ p : ℕ → ι, Inputs (fun n => E n (p n)) (along G p))
    {α : ℝ} (hα : 0 < α) :
    limsup (fun n => ⨆ p, (E n p).rejectionProb (G p) n α) atTop ≤ α := by
  have hlo (n : ℕ) : 0 ≤ ⨆ p, (E n p).rejectionProb (G p) n α :=
    Real.iSup_nonneg (fun _ => measureReal_nonneg)
  have hup (n : ℕ) : (⨆ p, (E n p).rejectionProb (G p) n α) ≤ 1 :=
    ciSup_le (fun p => (E n p).rejectionProb_le_one α)
  apply (limsup_le_iff (isCoboundedUnder_le_of_le atTop hlo)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hup))).mpr
  intro y hy
  obtain ⟨z, hz, hz'⟩ := exists_between hy
  have ht : ∀ᶠ n in atTop, ∀ p, (E n p).rejectionProb (G p) n α < z :=
    diagonal (fun p => size_along (h p) hα hz)
  exact ht.mono (fun _ hn => (ciSup_le (fun p => (hn p).le)).trans_lt hz')

end AHT.Size
