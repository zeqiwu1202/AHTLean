import AHT.Common.Pairing.JointLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AHT.Common.Pairing.Tree.Joint
open Classical

variable {ι A K : Type} [Fintype ι] [MeasurableSpace A] [Fintype A] [Nonempty A]
  (G : Set (Tree ι A))

/-- G is success at the root. The fallback branch is excluded by the
inductive success bound at every step used in the argument. -/
def Q : ℕ → Measure (Tree ι A)
  | 0 => iidTree ι A
  | m+1 => let M := step (Q m)
           if M G = 0 then M else cond M G

instance probQ (j : ℕ) : IsProbabilityMeasure (Q G j) := by
  induction j with
  | zero => rw [Q]; infer_instance
  | succ j ih =>
    rw [Q]
    split
    · infer_instance
    · exact cond_isProbabilityMeasure (by assumption)

def Success (p : ℝ) (j : ℕ) := ∀ m < j, (step (Q G m)).real Gᶜ ≤ p

theorem expand {p : ℝ} {j : ℕ} (hg : MeasurableSet G)
    (hp : 0 ≤ p) (hp' : p < 1) (H : Success G p j)
    (h m : ℕ) (hm : m ≤ j) (S : Set (Tree ι A)) :
    Q G m S ≤ ENNReal.ofReal ((1-p)⁻¹) ^ nodes (Fintype.card ι) h *
      growM (Q G (m-h)) h S := by
  let c := ENNReal.ofReal ((1-p)⁻¹)
  have hi : 0 < 1-p := by linarith
  induction h generalizing m S with
  | zero => simp [nodes,growM]
  | succ h ih =>
    have h1 : Q G m S ≤ c * step (Q G (m-1)) S := by
      cases m with
      | zero =>
        rw [Nat.zero_sub,Q,iid_step]
        exact le_mul_of_one_le_left' (by
          simpa [c] using (one_le_inv₀ hi).mpr (show 1-p ≤ 1 by linarith))
      | succ m =>
        have hb := H m hm
        rw [probReal_compl_eq_one_sub hg] at hb
        have he : ENNReal.ofReal (1-p) ≤ step (Q G m) G := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (step (Q G m)) G)]
          apply ENNReal.ofReal_le_ofReal
          change 1-p ≤ (step (Q G m)).real G
          linarith
        have hs := (ENNReal.ofReal_pos.mpr hi).trans_le he
        rw [Q, Nat.succ_sub_one]
        rw [if_neg hs.ne',cond_apply hg]
        exact mul_le_mul' (by unfold c; rw [ENNReal.ofReal_inv_of_pos hi]; exact ENNReal.inv_le_inv.mpr he)
          (measure_mono inter_subset_right)
    have h2 := step_le (μ := Q G (m-1)) (ν := growM (Q G (m-1-h)) h)
      (c := c^nodes (Fintype.card ι) h) (by unfold c; finiteness)
      (ih (m-1) (by omega)) S
    refine h1.trans ((mul_le_mul' (le_refl c) h2).trans_eq ?_)
    rw [growM,nodes,pow_add,pow_one,← pow_mul,← mul_assoc,Nat.mul_comm,
      show m-1-h = m-(h+1) by omega]

variable [Fintype K]

def cost (ι K : Type) [Fintype ι] [Fintype K] (h : ℕ) :=
  Fintype.card K * nodes (Fintype.card ι) h

theorem expand_all {p : ℝ} {j : ℕ} (hg : MeasurableSet G)
    (hp : 0 ≤ p) (hp' : p < 1) (H : Success G p j)
    (h : ℕ) (m : K → ℕ) (hm : ∀ i, m i ≤ j) {S : Set (K → Tree ι A)} (hs : MeasurableSet S) :
    (Measure.pi fun i => Q G (m i)).real S ≤ ((1-p)⁻¹) ^ cost ι K h *
      (Measure.pi fun i => growM (Q G (m i-h)) h).real S := by
  have he := pi_le (μ := fun i => Q G (m i)) (ν := fun i => growM (Q G (m i-h)) h)
    (by finiteness) (fun i => expand G hg hp hp' H h _ (hm i)) S hs
  have ht := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by exact inv_nonneg.mpr (by linarith)),← pow_mul,Nat.mul_comm] at ht
  exact ht

theorem avoid {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → X} (hf : MeasurePreserving f (μ.prod ν) μ)
    {S T : Set X} (hs : MeasurableSet S) (ht : MeasurableSet T)
    {q : ℝ} (hq : 0 ≤ q) (h₀ : ∀ x ∈ T, ∀ y, f (x,y) ∉ S)
    (h₁ : ∀ x, ν.real {y | f (x,y) ∈ S} ≤ q) :
    μ.real S ≤ (1 - μ.real T) * q := by
  have hb : μ S ≤ μ Tᶜ * ENNReal.ofReal q := by
    calc
      _ = (μ.prod ν) (f ⁻¹' S) := by
        rw [← Measure.map_apply hf.measurable hs,hf.map_eq]
      _ ≤ ∫⁻ x, Tᶜ.indicator (fun _ => ENNReal.ofReal q) x ∂μ := by
        rw [Measure.prod_apply (hs.preimage hf.measurable)]
        refine lintegral_mono fun x => ?_
        by_cases h : x ∈ T
        · have he : Prod.mk x ⁻¹' (f ⁻¹' S) = ∅ := by ext y; simp [h₀ x h y]
          rw [he,measure_empty]; exact bot_le
        · rw [Set.indicator_of_mem (mem_compl h)]
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).mpr (h₁ x)
      _ = _ := by rw [lintegral_indicator ht.compl,setLIntegral_const,mul_comm]
  have he := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hq] at he
  rw [← probReal_compl_eq_one_sub ht]
  exact he
