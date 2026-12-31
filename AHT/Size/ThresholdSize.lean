import AHT.Size.ThresholdGrid

/-! # Theorem 3.2(i) with the uniform empirical assumptions derived from B.7 -/

open MeasureTheory Real Filter
noncomputable section
namespace AHT.Size.Scan
open Threshold

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {m : ℕ} {p : ℕ → ι} {R : ∀ n, Row H X W Z n} {B C w₀ L q A F b : ℝ}
  {T : ℕ → ℕ → Set H} {T₀ : Set H}

def Bridge (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n)
    (T : ℕ → ℕ → Set H) : Prop :=
  ∃ c E w : ℝ, 0 < c ∧ 0 ≤ E ∧ 1/2 < w ∧
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, ∀ h ∈ T n i,
      c * ‖(R n).D.moment (R n).P h‖ ≤ ‖((R n).slot i).A ((R n).mu i h)‖ +
        E * (((reference S m p).law n i).s ^ 2) ^ (-w)

theorem empirical (h : Array S m p R B C w₀ L) (s : Sieve S m p R T T₀ q F)
    (bridge : Bridge S m p R T) (A : ℝ) :
    Array.Empirical S m p (enlarge S m p R T A) := by
  obtain ⟨c, E, w, hc, he, hw, hb⟩ := bridge
  let E' := max E (max (cost S.D A) (cost S.D A * B))
  have he' : E ≤ E' := le_max_left _ _
  refine ⟨E', c, w, he.trans he', hc, hw, ?_⟩
  filter_upwards [h.valid, s.comp, s.fit, hb, eventually_ge_atTop 1] with n hv hcomp hf hb' hn
  intro i hi ω hω
  have hω' : ω ∉ exceptional (R n) (reference S m p) i (T n i) S.D A :=
    fun hx => hω (Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩))
  have hu := errors (hv i hi) hn hω' (hcomp i hi) (hf i hi ω)
    (E := E') ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
    ((hb' i hi _ (hf i hi ω)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right he' (by positivity)) _))
  exact ⟨hu.vector, hu.scalar, hu.bridge⟩

/-- The fixed design can be shared across all null laws. The inputs of Han,
van der Vaart and Wellner, and Bousquet enter Empirical.weighted_threshold. -/
structure Entropy (R : ∀ n, Row H X W Z n) (T₀ : Set H) (q F : ℝ) : Prop where
  pos : 0 ≤ F
  bousquet : Empirical.Bousquet Z ℕ
  vdw : Empirical.VanDerVaartWellner.{0,0}
  class_bound : ∃ (D : Design H X W Z) (M : ℝ), 0 ≤ M ∧
    (∀ᶠ n in atTop, (R n).D = D) ∧ Empirical.sieveEntropy D T₀ M q ∧
    Empirical.HanOne.{0,0} (Empirical.powerIndex q)
      (max 1 (Empirical.entropyConstant q M * (F+1)^(Empirical.powerIndex q)))

theorem thresholds (h : Entropy R T₀ q F) (hq : 0 ≤ q) (B : ℝ) :
    ∃ A, 0 < A ∧ ∀ᶠ n in atTop, Empirical.thresholdResult (R n).D T₀ q F (√B+B) A := by
  obtain ⟨D,M,hM,he,hc,han⟩ := h.class_bound
  obtain ⟨A,ha,hA⟩ := Empirical.weighted_threshold D (C₀ := √B+B)
    hq h.pos hM hc h.bousquet han h.vdw
  refine ⟨A,ha,?_⟩
  filter_upwards [he] with n hn
  rw [hn]
  exact hA

/-- The entropy and projection bounds yield the comparison conditions
via the weighted threshold inequalities. -/
theorem from_thresholds (h : Array S m p R B C w₀ L) (s : Sieve S m p R T T₀ q F)
    (ent : Entropy R T₀ q F) (bridge : Bridge S m p R T)
    (tail : Tails b) (dobler : Array.Dobler S m p R) :
    Conditions (fun n => (R n).experiment (reference S m p)) (reference S m p) := by
  obtain ⟨A,ha,ht⟩ := thresholds ent s.qlo B
  have h' := enlarged h (failures_small h s ha.le ht)
  have prep : Prepared S m p (enlarge S m p R T A) :=
    ⟨B,C,w₀,L,h',Or.inl (empirical h s bridge A)⟩
  exact prep.conditions tail dobler

def Model (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n) : Prop :=
  (∃ B C w₀ L, Array S m p R B C w₀ L) ∧
  ((∀ᶠ n in atTop, (R n).D.τ = 1/2) ∨
    ∃ T T₀ q F, Sieve S m p R T T₀ q F ∧ Entropy R T₀ q F ∧ Bridge S m p R T)

theorem Model.conditions (h : Model S m p R) (tail : Tails b) (dobler : Array.Dobler S m p R) :
    Conditions (fun n => (R n).experiment (reference S m p)) (reference S m p) := by
  obtain ⟨⟨_,_,_,_,ha⟩, hm | ⟨_,_,_,_,hs,he,hb⟩⟩ := h
  · exact ha.conditions tail dobler (Array.from_median hm)
  · exact from_thresholds ha hs he hb tail dobler

/-- Uniform size on the observable sample space. -/
theorem adaptive_size (A : Adaptive Z) (M : Problem ι Z) [Nonempty M.null]
    (S : RES.Scan M.null) (m : ℕ) (R : ∀ n, M.null → Row H X W Z n)
    {α : ℝ} (hα : 0 < α) (tail : Tails b)
    (dobler : ∀ p : ℕ → M.null, Array.Dobler S m p (fun n => R n (p n)))
    (design : ∀ p : ℕ → M.null, Model S m p (fun n => R n (p n)))
    (law : ∀ n p, (R n p).P = (M.law p.val : Measure Z))
    (link : ∀ n p, Observable A (grid S m p) (R n p) α) :
    limsup (fun n => M.size (A.test n)) atTop ≤ α := by
  refine A.size_reduction M (fun n a => (R n a).experiment (grid S m a))
    (grid S m) hα (fun p => ((design p).conditions tail (dobler p)).toInputs) ?_
  intro n p
  rw [(link n p).rejection, law]
  rfl

end AHT.Size.Scan
