import AHT.Power.MeasurableFit
import AHT.Main.Rule

/-!
# A measurable NPQIV rejection event

Measurability of the singular values and of the sample Gram entries
suffices. This formulation is invariant to the choice of output
coordinates of the empirical instrument matrix.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace AHT.RES.Scan

variable {P Ω : Type*} [MeasurableSpace Ω] (S : Scan P) {n : ℕ} {f : Ω → ℕ → ℝ}

theorem measurable_cutoff (hm : ∀ i, Measurable fun z => f z i) :
    Measurable fun z => S.cutoff n (f z) := by
  classical
  have he (i : ℕ) : MeasurableSet {z | S.eligible n (f z) i} := by
    rw [show {z | S.eligible n (f z) i} =
      {_z : Ω | 1 ≤ i ∧ S.k n i < n} ∩ {z | f z i ≤ S.threshold n i} by
        ext; simp [eligible,and_assoc]]
    exact (MeasurableSet.const _).inter (measurableSet_le (hm i) measurable_const)
  have hx : MeasurableSet {z | ∃ i, S.eligible n (f z) i} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion he
  have h (m : ℕ) : MeasurableSet {z | S.cutoff n (f z) = m} := by
    have hset : {z | S.cutoff n (f z) = m} =
        ({z | S.eligible n (f z) m} ∩ {z | ∀ i < m, ¬S.eligible n (f z) i}) ∪
        ({z | ∃ i, S.eligible n (f z) i}ᶜ ∩ {_z : Ω | S.bar n + 1 = m}) := by
      ext z
      simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff]
      by_cases h : ∃ i, S.eligible n (f z) i
      · rw [cutoff,dif_pos h,Nat.find_eq_iff]
        simp [h]
      · have hn : ¬S.eligible n (f z) m := fun ht => h ⟨m,ht⟩
        rw [cutoff,dif_neg h]
        simp [hn,h]
    rw [hset]
    refine ((he m).inter ?_).union (hx.compl.inter (MeasurableSet.const _))
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (MeasurableSet.const (i < m)).imp (he i).compl
  exact measurable_to_nat fun _ => h _

theorem measurable_slot (hm : ∀ i, Measurable fun z => f z i) (i : ℕ) :
    MeasurableSet {z | i ∈ S.slots n (f z)} := by
  simp only [slots,Finset.mem_filter,Finset.mem_range,Set.setOf_and]
  exact (measurableSet_lt measurable_const (S.measurable_cutoff hm)).inter (MeasurableSet.const _)

theorem measurable_critical (hm : ∀ i, Measurable fun z => f z i) (α : ℝ) (i : ℕ) :
    Measurable fun z => S.critical α n i (f z) := by
  let q (m : ℕ) := (Size.GammaLaw.canonical (Size.Scan.root_pos S n i)).critical
    (α / ((Finset.range m).filter (fun l => S.k n l < n)).card)
  exact (measurable_of_countable q).comp (S.measurable_cutoff hm)

end AHT.RES.Scan

namespace AHT.NPQIV.Rule
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : RES.Scan P} {D : Design I X W Z} (A : Rule S D) {n : ℕ}

/-- Only entries on the observed sample are used. -/
def GramMeasurable : Prop :=
  ∀ n i (k l : Fin n), Measurable fun z : Fin n → Z =>
    ⟪A.instrument n i z (D.w (z k)),A.instrument n i z (D.w (z l))⟫

theorem gram_of_measurable
    (hm : ∀ n i (k : Fin n), Measurable fun z : Fin n → Z =>
      A.instrument n i z (D.w (z k))) : A.GramMeasurable :=
  fun n i k l => ((hm n i k).stronglyMeasurable.inner (hm n i l).stronglyMeasurable).measurable

theorem inner_measurable (hm : A.GramMeasurable) (i : ℕ) (h : I) (k l : Fin n) :
    Measurable fun z : Fin n → Z => ⟪A.scores i z h k,A.scores i z h l⟫ := by
  simp only [scores,real_inner_smul_left,real_inner_smul_right]
  exact ((D.score_meas h).comp (measurable_pi_apply l)).mul
    (((D.score_meas h).comp (measurable_pi_apply k)).mul (hm n i k l))

theorem objective_measurable (hm : A.GramMeasurable) (i : ℕ) (h : I) :
    Measurable fun z : Fin n → Z => A.objective i z h := by
  simp only [objective,← real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right]
  simp only [sum_inner,inner_sum]
  exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
    Finset.measurable_sum _ fun _ _ => A.inner_measurable hm i h _ _))

theorem statistic_measurable (hm : A.GramMeasurable) (i : ℕ) (h : I) :
    Measurable fun z : Fin n → Z => A.statistic i z h := by
  simp only [statistic,Power.quadratic,Power.off_sum]
  exact (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
    A.inner_measurable hm i h k l).div measurable_const

theorem isTest_of_measurable (hσ : ∀ n i, Measurable fun z => A.singular n z i)
    (hf : ∀ n i, Measurable fun z : Fin n → Z => A.statistic i z (A.fit n i z)) (α : ℝ) :
    A.IsTest α := by
  intro n
  rw [rejection,Set.setOf_exists]
  exact MeasurableSet.iUnion fun i => (S.measurable_slot (hσ n) i).inter
    (measurableSet_lt (S.measurable_critical (hσ n) α i) (hf n i))

/-- A measurable exact fit for each slot, with the same objective as
the observable rule. -/
def minimizer (hm : A.GramMeasurable) (i : ℕ) {T : Set I}
    (hne : T.Nonempty) (hs : Power.PointwiseMeasurable (D.score '' T)) :
    Power.RestrictedFit T (fun z : Fin n → Z => A.objective i z) :=
  Classical.choice (Power.measurable_fit D hne hs (fun h _ => A.objective_measurable hm i h)
    (by
      intro z f _ g _ he
      have e : A.scores i z f = A.scores i z g := by
        funext k
        rw [scores,scores,he k]
      rw [objective,objective,e]))

/-- The observable singular values and instruments determine the criterion.
Measurability of a restricted fit follows from the sieve conditions. -/
structure FitConditions (T : ℕ → ℕ → Set I) : Prop where
  gram : A.GramMeasurable
  singular : ∀ n i, Measurable fun z => A.singular n z i
  nonempty : ∀ n i, (T n i).Nonempty
  measurable : ∀ n i, Power.PointwiseMeasurable (D.score '' T n i)

namespace FitConditions

variable {A} {T : ℕ → ℕ → Set I} (h : A.FitConditions T)

def selectedFit (n i : ℕ) : Power.RestrictedFit (T n i) (fun z : Fin n → Z => A.objective i z) :=
  A.minimizer h.gram i (h.nonempty n i) (h.measurable n i)

def rule : Rule S D where
  singular := A.singular
  instrument := A.instrument
  fit n i z := (h.selectedFit n i).fit z

theorem mem (n i : ℕ) (z : Fin n → Z) : h.rule.fit n i z ∈ T n i :=
  (h.selectedFit n i).mem z

theorem optimal (n i : ℕ) (z : Fin n → Z) (f : I) (hf : f ∈ T n i) :
    h.rule.objective i z (h.rule.fit n i z) ≤ h.rule.objective i z f :=
  (h.selectedFit n i).optimal z f hf

theorem fit_measurable [MeasurableSpace I] (n i : ℕ) : Measurable (h.rule.fit n i) :=
  measurable_subtype_coe.comp (h.selectedFit n i).measurable

theorem fitted_measurable (n i : ℕ) :
    Measurable fun z : Fin n → Z => h.rule.statistic i z (h.rule.fit n i z) :=
  (h.selectedFit n i).statistic (U := fun z f => A.statistic i z f)
    fun f => A.statistic_measurable h.gram i f

theorem isTest (α : ℝ) : h.rule.IsTest α :=
  h.rule.isTest_of_measurable h.singular h.fitted_measurable α

def coordinates {law : P → ProbabilityMeasure Z}
    {G : RES.Family S (fun p => (law p : Measure Z))} (R : Coordinates A G) :
    Coordinates h.rule G where
  basis := R.basis
  measurable := R.measurable
  same := R.same
  envelope := R.envelope
  singular := R.singular
  convert := R.convert

end FitConditions
end AHT.NPQIV.Rule
