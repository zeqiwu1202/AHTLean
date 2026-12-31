import AHT.Applications.Design.Clipped

/-! A finite random utility choice probability is the derivative of
the translated maximum's location. This proof needs neither a density
of the maximum nor a separate no-ties premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Gumbel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Ω → ℝ} {i : I}

def raise (i : I) (t : ℝ) (j : I) := if j = i then t else 0

def best (U : I → Ω → ℝ) (i : I) (t : ℝ) : Ω → ℝ :=
  Finset.univ.sup' ⟨i,Finset.mem_univ i⟩ (fun j ω => U j ω + raise i t j)

def choose (U : I → Ω → ℝ) (i : I) := {ω | ∀ j, U j ω ≤ U i ω}

theorem best_meas (h : ∀ j, Measurable (U j)) (i : I) (t : ℝ) :
    Measurable (best U i t) :=
  Finset.measurable_sup' _ (fun j _ => (h j).add_const _)

section
omit [MeasurableSpace Ω]

theorem best_le (U : I → Ω → ℝ) (i : I) (t : ℝ) (ω : Ω) (a : ℝ) :
    best U i t ω ≤ a ↔ ∀ j, U j ω + raise i t j ≤ a := by
  simp only [best,Finset.sup'_apply,Finset.sup'_le_iff,Finset.mem_univ,forall_const]

theorem gain (U : I → Ω → ℝ) (i : I) (t : ℝ) (ω : Ω) (j : I) :
    U j ω + raise i t j ≤ best U i t ω := (best_le _ _ _ _ _).mp le_rfl j

theorem initial (U : I → Ω → ℝ) (i : I) (ω : Ω) (j : I) :
    U j ω ≤ best U i 0 ω := by simpa [raise] using gain U i 0 ω j

theorem bound (U : I → Ω → ℝ) (i : I) (t : ℝ) (ω : Ω) :
    |best U i t ω - best U i 0 ω| ≤ |t| := by
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add,best_le,best_le]
  constructor
  · intro j
    unfold raise
    split <;> linarith [initial U i ω j,le_abs_self t,abs_nonneg t]
  intro j
  have h := gain U i t ω j
  simp only [raise,ite_self,add_zero] at h ⊢
  split at h <;> linarith [neg_le_abs t,abs_nonneg t]

theorem lower (U : I → Ω → ℝ) (i : I) (t : ℝ) (ω : Ω) :
    (choose U i).indicator (fun _ => t) ω ≤ best U i t ω - best U i 0 ω := by
  by_cases h : ω ∈ choose U i
  · rw [indicator_of_mem h,le_sub_iff_add_le]
    have he : best U i 0 ω ≤ U i ω := by
      apply (best_le _ _ _ _ _).mpr
      simpa only [raise,ite_self,add_zero] using (show ∀ j, U j ω ≤ U i ω from h)
    have ht := gain U i t ω i
    simp only [raise,if_pos] at ht
    linarith
  rw [indicator_of_notMem h,sub_nonneg]
  simp only [choose,mem_setOf_eq,not_forall,not_le] at h
  obtain ⟨k,hk⟩ := h
  have hi : k ≠ i := by rintro rfl; exact (lt_irrefl _ hk)
  apply (best_le _ _ _ _ _).mpr
  intro j
  simp only [raise,ite_self,add_zero]
  by_cases he : j = i
  · subst j
    exact hk.le.trans (by simpa [raise,hi] using gain U i t ω k)
  simpa [raise,he] using gain U i t ω j

end

theorem probability (h : ∀ j, Measurable (U j)) (i : I) {d : ℝ → ℝ} {p : ℝ}
    (hF : ∀ t x, μ.real {ω | best U i t ω ≤ x} =
      μ.real {ω | best U i 0 ω ≤ x-(d t-d 0)})
    (hd : HasDerivAt d p 0) :
    μ.real (choose U i) = p := by
  let r := μ.real (choose U i)
  have hm : MeasurableSet (choose U i) :=
    by
      simp only [choose,setOf_forall]
      exact MeasurableSet.iInter (fun j => measurableSet_le (h j) (h i))
  have ha (t : ℝ) : r*t ≤ d t - d 0 := by
    have ht := shift (best_meas h i t) (best_meas h i 0) _ (hF t) (bound U i t)
    have hi : Integrable (fun ω => best U i t ω-best U i 0 ω) μ :=
      Integrable.of_bound ((best_meas h i t).sub (best_meas h i 0)).aestronglyMeasurable |t|
        (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (bound U i t ω))
    rw [← ht,show r*t = _ from (integral_indicator_const (μ := μ) t hm).symm]
    exact integral_mono ((integrable_const t).indicator hm) hi (lower U i t)
  have he : IsLocalMin (fun t => d t-r*t) 0 := by
    filter_upwards with t
    change d 0-r*0 ≤ d t-r*t
    linarith [ha t]
  have hz := he.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id' 0).const_mul r))
  exact (sub_eq_zero.mp (by simpa only [mul_one] using hz : p-r=0)).symm

end AHT.Applications.Design.Gumbel
