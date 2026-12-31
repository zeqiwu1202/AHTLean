import AHT.Core.Model
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.LiminfLimsup

/-! Measurable tests, i.i.d. experiments and both worst-case errors.
The convention for a supremum of an empty class of probabilities is zero. -/
open MeasureTheory Filter
noncomputable section
namespace AHT

structure Test (Ω : Type*) [MeasurableSpace Ω] where
  reject : Ω → ℝ
  measurable : Measurable reject
  bounds : ∀ x, reject x ∈ Set.Icc (0 : ℝ) 1

namespace Test
variable {Ω : Type*} [MeasurableSpace Ω]

def binary (T : Test Ω) : Prop := ∀ x, T.reject x = 0 ∨ T.reject x = 1

def event (s : Set Ω) (hs : MeasurableSet s) : Test Ω where
  reject := s.indicator 1
  measurable := measurable_one.indicator hs
  bounds x := by by_cases h : x ∈ s <;> simp [h]

theorem event_binary (s : Set Ω) (hs : MeasurableSet s) : (event s hs).binary := by
  intro x
  by_cases h : x ∈ s <;> simp [event, h]

instance : Nonempty (Test Ω) := ⟨event ∅ MeasurableSet.empty⟩
instance : Nonempty {T : Test Ω // T.binary} :=
  ⟨⟨_, event_binary ∅ MeasurableSet.empty⟩⟩

variable (T : Test Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]

def mean : ℝ := ∫ x, T.reject x ∂μ

theorem integrable : Integrable T.reject μ := by
  refine (integrable_const (1 : ℝ)).mono' T.measurable.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (T.bounds x).1]
  exact (T.bounds x).2

theorem mean_mem : T.mean μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (T.bounds x).1, ?_⟩
  calc
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
      integral_mono (T.integrable μ) (integrable_const _) fun x => (T.bounds x).2
    _ = 1 := by simp

theorem mean_accept : (∫ x, 1 - T.reject x ∂μ) = 1 - T.mean μ := by
  rw [integral_sub (integrable_const _) (T.integrable μ)]
  simp [mean]

omit [IsProbabilityMeasure μ] in
theorem mean_event (s : Set Ω) (hs : MeasurableSet s) :
    (event s hs).mean μ = μ.real s := integral_indicator_one hs

omit [IsProbabilityMeasure μ] in
theorem mean_binary (hb : T.binary) : T.mean μ = μ.real {x | T.reject x = 1} := by
  have hm : MeasurableSet {x | T.reject x = 1} := T.measurable (measurableSet_singleton 1)
  rw [← integral_indicator_one hm, mean]
  apply integral_congr_ae
  filter_upwards with x
  rcases hb x with h | h <;> simp [h, Set.indicator]

theorem accept_binary (hb : T.binary) : 1 - T.mean μ = μ.real {x | T.reject x = 0} := by
  have hm : MeasurableSet {x | T.reject x = 0} := T.measurable (measurableSet_singleton 0)
  rw [← T.mean_accept, ← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with x
  rcases hb x with h | h <;> simp [h, Set.indicator]

end Test

structure Problem (P Z : Type*) [MeasurableSpace Z] where
  law : P → ProbabilityMeasure Z
  null : Set P
  distance : P → ℝ

namespace Problem
variable {P Z : Type*} [MeasurableSpace Z] (M : Problem P Z)

def ofMoments {H : Type*} (C : Classes H) (E : P → Type*) [∀ p, NormedAddCommGroup (E p)]
    (law : P → ProbabilityMeasure Z) (m : ∀ p, H → E p) : Problem P Z where
  law := law
  null := {p | C.isNull (m p)}
  distance p := C.separation (m p)

def sample (p : P) (n : ℕ) : Measure (Fin n → Z) :=
  Measure.pi fun _ => (M.law p : Measure Z)

instance sample_prob (p : P) (n : ℕ) : IsProbabilityMeasure (M.sample p n) := by
  unfold sample
  infer_instance

def alternative (δ : ℝ) : Set P := {p | δ ≤ M.distance p}

variable {n : ℕ} (T : Test (Fin n → Z))

def size : ℝ := sSup ((fun p => T.mean (M.sample p n)) '' M.null)
def miss (δ : ℝ) : ℝ := sSup ((fun p => 1 - T.mean (M.sample p n)) '' M.alternative δ)
def risk (δ : ℝ) : ℝ := M.size T + M.miss T δ

theorem size_nonneg : 0 ≤ M.size T := by
  apply Real.sSup_nonneg
  rintro _ ⟨p, _, rfl⟩
  exact (T.mean_mem _).1

theorem miss_nonneg (δ : ℝ) : 0 ≤ M.miss T δ := by
  apply Real.sSup_nonneg
  rintro _ ⟨p, _, rfl⟩
  exact sub_nonneg.mpr (T.mean_mem _).2

theorem size_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ p ∈ M.null, T.mean (M.sample p n) ≤ b) :
    M.size T ≤ b :=
  Real.sSup_le (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) hb

theorem miss_le {δ b : ℝ} (hb : 0 ≤ b)
    (h : ∀ p ∈ M.alternative δ, 1 - T.mean (M.sample p n) ≤ b) :
    M.miss T δ ≤ b :=
  Real.sSup_le (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) hb

theorem le_size {p : P} (hp : p ∈ M.null) : T.mean (M.sample p n) ≤ M.size T :=
  le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (T.mean_mem _).2⟩ ⟨p, hp, rfl⟩

theorem le_miss {p : P} {δ : ℝ} (hp : p ∈ M.alternative δ) :
    1 - T.mean (M.sample p n) ≤ M.miss T δ :=
  le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact sub_le_self _ (T.mean_mem _).1⟩ ⟨p, hp, rfl⟩

theorem risk_nonneg (δ : ℝ) : 0 ≤ M.risk T δ :=
  add_nonneg (M.size_nonneg T) (M.miss_nonneg T δ)

theorem risk_le (δ : ℝ) : M.risk T δ ≤ 2 := by
  rw [risk, ← one_add_one_eq_two]
  exact add_le_add (M.size_le T zero_le_one fun _ _ => (T.mean_mem _).2)
    (M.miss_le T zero_le_one fun _ _ => sub_le_self _ (T.mean_mem _).1)

theorem risk_antitone : Antitone (M.risk T) := by
  intro a b hab
  exact add_le_add le_rfl (M.miss_le T (M.miss_nonneg T a)
    fun p hp => M.le_miss T (p := p) (hab.trans hp))

def randomized (k : ℕ) (δ : ℝ) := ⨅ S : Test (Fin k → Z), M.risk S δ
def minimax (k : ℕ) (δ : ℝ) := ⨅ S : {t : Test (Fin k → Z) // t.binary}, M.risk S.val δ

variable (n : ℕ) (δ : ℝ)
theorem randomized_nonneg : 0 ≤ M.randomized n δ := le_ciInf fun _ => M.risk_nonneg _ _
theorem randomized_le (S : Test (Fin n → Z)) : M.randomized n δ ≤ M.risk S δ :=
  ciInf_le ⟨0, by rintro _ ⟨U, rfl⟩; exact M.risk_nonneg U δ⟩ S

theorem randomized_le_minimax : M.randomized n δ ≤ M.minimax n δ :=
  le_ciInf fun _ => M.randomized_le _ _ _

theorem minimax_le : M.minimax n δ ≤ 1 := by
  let S := Test.event (∅ : Set (Fin n → Z)) MeasurableSet.empty
  have hs : M.size S ≤ 0 := M.size_le S le_rfl fun _ _ => by simp [S, Test.mean_event]
  have hm : M.miss S δ ≤ 1 :=
    M.miss_le S zero_le_one fun _ _ => sub_le_self _ (S.mean_mem _).1
  have hi : M.minimax n δ ≤ M.risk S δ :=
    ciInf_le (f := fun U : {t : Test (Fin n → Z) // t.binary} => M.risk U.val δ)
      ⟨0, by rintro _ ⟨U, rfl⟩; exact M.risk_nonneg U.val δ⟩
      ⟨S, Test.event_binary _ _⟩
  exact hi.trans ((add_le_add hs hm).trans_eq (zero_add _))

theorem randomized_antitone : Antitone (M.randomized n) := by
  intro a b h
  exact le_ciInf fun S => (M.randomized_le n b S).trans (M.risk_antitone S h)

end Problem
end AHT
