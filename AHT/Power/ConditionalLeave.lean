import AHT.Power.DictionaryTail

/-! Conditional leave-one-out bound in B.16. Splitting off coordinate i
gives the actual conditional law of the remaining sample as a product.
The event here ranges over the entire enlarged class. -/
namespace AHT.Power
noncomputable section
open MeasureTheory ProbabilityTheory Blocks Empirical Real Module
open scoped RealInnerProductSpace

universe u
variable {I X W : Type*} {Z : Type u}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ] {B C K q t : ℝ}
  {S : Set I} {n J k : ℕ} {A : Tree (D.eval '' S)} {Q : W → Vec J}

open scoped ENNReal

private theorem sqrt_scaled (x : ℝ) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    √(x/n)*n = √x*√n := by
  rw [sqrt_div hx]
  calc
    _ = √x/√n*(√n*√n) := by rw [mul_self_sqrt (by positivity)]
    _ = _ := by have := sqrt_pos.mpr (by positivity : 0 < (n:ℝ)); field_simp

theorem fullBudget_mono {m : ℕ} (hm : 0 < m) (hn : m ≤ n) (hk : 0 < K)
    (hc : 1 ≤ C) (hj : 0 < k) (hq : q < 1) (ht : 0 ≤ t) :
    fullBudget K q C m k t ≤ fullBudget K q C n k t := by
  have hn' := hm.trans_le hn
  have hl : 0 ≤ log (2*k) := log_nonneg (by
    have : 1 ≤ (k:ℝ) := by exact_mod_cast hj
    linarith)
  have hp := thresholdConstant_pos hk hc q
  simp only [fullBudget,Net.fluctuation,scalarRate,if_neg (not_lt.mpr hq.le),correction,
    if_neg hq.ne,one_mul,mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
    div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),sqrt_scaled _ ht hm,sqrt_scaled _ ht hn',
    sqrt_scaled _ hl hm,sqrt_scaled _ hl hn']
  gcongr

def leaveSection (F : D.ConditionalDensity μ B) (A : Tree (D.eval '' S)) (Q : W → Vec J)
    (a : ℝ) (m : ℕ) : Set (Z × (Fin m → Z)) :=
  {p | ∃ f ∈ A.extended, ‖Q (D.w p.1)‖ * a <
      |⟪Q (D.w p.1),∑ j, sampleResidual F Q p.2 f j⟫|}

namespace Data
variable (h : Data μ A Q C K q) (F : D.ConditionalDensity μ B)
  {b : W → Vec k} (g : Data μ A b C K q)
  {U : Vec J →ₗᵢ[ℝ] Vec k} (e : Q = rowInstrument U b)
include h

theorem leave_meas (a : ℝ) (m : ℕ) : MeasurableSet (leaveSection F A Q a m) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  have hw := selected_instruments D h.hm h.hg h.hv
  obtain ⟨f,hf,hd⟩ := countable_scores (expanded D) h.hne (expanded_pointwise A h.hpm)
  let E := fun i : ℕ => {p : Z × (Fin m → Z) | ‖Q (D.w p.1)‖*a <
      |⟪Q (D.w p.1),∑ j, sampleResidual F Q p.2 (f i) j⟫|}
  have he : leaveSection F A Q a m = ⋃ i, E i := by
    ext p
    rw [Set.mem_iUnion]
    refine ⟨?_,fun ⟨i,hi⟩ => ⟨f i,hf i,hi⟩⟩
    rintro ⟨u,hu,hx⟩
    obtain ⟨s,hs⟩ := hd u hu
    let v := Q (D.w p.1)
    let r := instrumentWeight D Q v
    have hm : Measurable r :=
      (stronglyMeasurable_const.inner (h.hm.comp_measurable D.w_meas)).measurable
    have hb (z : Z) : |r z| ≤ ‖v‖*(C*√J) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.hg _) (norm_nonneg _))
    have hr (l : X → ℝ) (hl : l ∈ A.extended) :
        ⟪v,∑ j, sampleResidual F Q p.2 l j⟫ =
          ∑ j, direction (expanded D) μ r l (p.2 j) := by
      rw [inner_sum]
      simp_rw [show r = instrumentWeight D Q v from rfl,direction_eq F hw v (extended_meas A _ hl)]
      rfl
    rw [hr u hu] at hx
    have hh := hx.trans_le (dense_limit (expanded D) μ hs hm hb p.2)
    obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup hh
    refine ⟨i,?_⟩
    change ‖v‖ * a < |⟪v,∑ j, sampleResidual F Q p.2 (f i) j⟫|
    rw [hr _ (hf i)]
    exact hi
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  have hm : StronglyMeasurable (fun p : Z × (Fin m → Z) => Q (D.w p.1)) :=
    h.hm.comp_measurable (D.w_meas.comp measurable_fst)
  have hc := hw.feature F.outcomeKernel h.hG (fun z => h.hg z.2) measurable_fst
    ⟨D.level.1.le,D.level.2.le⟩ (extended_meas A _ (hf i))
  have hs : StronglyMeasurable (fun p : Z × (Fin m → Z) =>
      ∑ j, sampleResidual F Q p.2 (f i) j) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _ =>
      hc.meas.comp_measurable ((obs_meas D j).comp measurable_snd))
  simpa only [Real.norm_eq_abs] using measurableSet_lt (hm.norm.mul_const a).measurable
    (hm.inner (𝕜 := ℝ) hs).measurable.norm

include g e

/-- The conditional probability at a given observation z. When the
instrument vanishes, the strict event is empty. -/
theorem conditional_leave (hn : 0 < n) (hq : q < 1) (ht : 0 ≤ t) (z : Z) :
    (iid μ n).real (Prod.mk z ⁻¹' leaveSection F A Q (fullBudget K q C (n+1) k t) n) ≤
      exp (-t) := by
  let v := Q (D.w z)
  by_cases hz : v = 0
  · change Q (D.w z) = 0 at hz
    simp [leaveSection,hz,(exp_pos _).le]
  have hp := norm_pos_iff.mpr hz
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h.fixed_K F g e hn ht _ hu)
  rintro x ⟨f,hf,hx⟩
  refine ⟨f,hf,lt_of_le_of_lt (fullBudget_mono hn (Nat.le_succ n) g.hk g.hC g.hj hq ht) ?_⟩
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,lt_div_iff₀' hp]
  exact hx

theorem leave (hn : 2 ≤ n) (hq : q < 1) (ht : 0 ≤ t) (i : Fin n) :
    (iid μ n).real {x | ∃ f ∈ A.extended, ‖Q (D.w (x i))‖ * fullBudget K q C n k t <
      |⟪Q (D.w (x i)),rest (sampleResidual F Q x f) i⟫|} ≤ exp (-t) := by
  cases n with
  | zero => omega
  | succ m =>
    let E := leaveSection F A Q (fullBudget K q C (m+1) k t) m
    have hm := h.leave_meas F (fullBudget K q C (m+1) k t) m
    have hp : MeasurePreserving (fun x : Fin (m+1) → Z => (x i,fun j => x (i.succAbove j)))
        (iid μ (m+1)) (μ.prod (iid μ m)) := measurePreserving_piFinSuccAbove (fun _ => μ) i
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mp
    refine le_trans (measure_mono ?_) ((hp.measure_preimage hm.nullMeasurableSet).le.trans ?_)
    · rintro x ⟨f,hf,hx⟩
      refine ⟨f,hf,?_⟩
      rw [rest,Finset.sum_erase_eq_sub (Finset.mem_univ i),Fin.sum_univ_succAbove _ i,
        add_sub_cancel_left] at hx
      exact hx
    · rw [Measure.prod_apply hm]
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal (exp (-t))) ?_).trans (by simp)
      intro z
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mpr
        (h.conditional_leave F g e (by omega : 0 < m) hq ht z)

end Data
end
end AHT.Power
