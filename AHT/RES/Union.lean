import AHT.RES.Localization
import AHT.External.Empirical
import Mathlib.Algebra.Order.Field.GeomSum

/-! Uniform control of an event on the full deterministic upper grid. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace AHT.RES.Scan
variable {P Z : Type*} [MeasurableSpace Z] (S : Scan P)

theorem sum_bound (n m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∑ i ∈ Finset.range m, C / (S.J n i : ℝ)^2 ≤ 2*C / (start S.d S.e n : ℝ)^2 := by
  have hi (i : ℕ) : C / (S.J n i : ℝ)^2 =
      C / (start S.d S.e n : ℝ)^2 * ((1:ℝ)/4)^i := by
    rw [Jreal, mul_pow, pow_right_comm, div_mul_eq_mul_div, div_pow, one_pow]
    norm_num
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num)]
  have he : (((1:ℝ)/4)^m-1)/(1/4-1) ≤ 2 := by
    rw [div_le_iff_of_neg (by norm_num)]
    linarith [show 0 ≤ ((1:ℝ)/4)^m by positivity]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem grid_failure {μ : P → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
    (good : ∀ n : ℕ, P → ℕ → Set (Fin n → Z)) {C : ℝ} (hC : 0 ≤ C)
    (tail : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p,
      (Empirical.iid (μ p) n).real (good n p i)ᶜ ≤ C / (S.J n i : ℝ)^2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real
      {x | ∀ i ≤ S.plus n p, x ∈ good n p i}ᶜ ≤ ε := by
  have hlim : Tendsto (fun n => 2*C / (start S.d S.e n : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (start_top S.hd S.e))
  filter_upwards [tail, hlim.eventually (gt_mem_nhds he)] with n ht hn
  intro p
  have hsub : {x | ∀ i ≤ S.plus n p, x ∈ good n p i}ᶜ ⊆
      ⋃ i ∈ Finset.range (S.plus n p+1), (good n p i)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hx
    push Not at hx
    obtain ⟨i,hi,hx⟩ := hx
    exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hx⟩
  refine (measureReal_mono hsub (measure_ne_top (Empirical.iid (μ p) n) _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum ?_).trans ((S.sum_bound n _ hC).trans (le_of_lt hn))))
  intro i hi
  exact ht p i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end AHT.RES.Scan
