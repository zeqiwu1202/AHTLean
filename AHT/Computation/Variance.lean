import AHT.Computation.Separated

/-! Lower and upper bounds for the variance in the regularization term. -/
noncomputable section
open MeasureTheory Filter Finset
namespace AHT.Regularization
open Empirical
variable {n : ℕ} {Z : Type*}

def average (x : Fin n → ℝ) := (∑ i, x i) / n
def dispersion (x : Fin n → ℝ) := (∑ i, (x i - average x)^2) / n

theorem dispersion_nonneg (x : Fin n → ℝ) : 0 ≤ dispersion x := by
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem dispersion_upper {x : Fin n → ℝ} {C : ℝ} (hn : 0 < n) (h : ∀ i, |x i| ≤ C) :
    dispersion x ≤ C^2 := by
  have hp : 0 < (n:ℝ) := by positivity
  have he : (∑ i, x i) = average x * n := (div_mul_cancel₀ _ hp.ne').symm
  rw [dispersion, div_le_iff₀ hp]
  calc
    _ = ∑ i, (x i ^ 2 - x i * (2*average x) + (average x)^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = ∑ i, x i ^ 2 - (n:ℝ) * (average x)^2 := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul, he]; ring
    _ ≤ ∑ i, x i ^ 2 := sub_le_self _ (by positivity)
    _ ≤ ∑ _ : Fin n, C^2 := sum_le_sum fun i _ => sq_le_sq.mpr ((h i).trans (le_abs_self _))
    _ = _ := by simp [mul_comm]

theorem pair_cost (x : Fin n → ℝ) (a : ℝ) :
    ∑ i : Fin (n/2), (x (left i) - x (right i))^2 ≤ 2 * ∑ j, (x j-a)^2 := by
  let cost (j : Fin n) := (x j-a)^2
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin (n/2))) : Set (Fin (n/2))) (block (n := n)) :=
    fun _ _ _ _ h => disjoint h
  calc
    _ ≤ ∑ i : Fin (n/2), 2 * ∑ j ∈ block i, cost j := by
      apply sum_le_sum
      intro i _
      have hne : left i ≠ right i := by simp [left,right]
      rw [block, sum_pair hne]
      unfold cost
      nlinarith [sq_nonneg (x (left i) + x (right i) - 2*a)]
    _ = 2 * ∑ j ∈ univ.biUnion block, cost j := by rw [sum_biUnion hd, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by norm_num)

theorem separated_cost (Y : Z → ℝ) (ω : Fin n → Z) (t : ℝ) (ht : 0 ≤ t)
    (i : Fin (n/2)) : t^2 * far Y t (pair i ω) ≤ (Y (ω (left i)) - Y (ω (right i)))^2 := by
  by_cases h : pair i ω ∈ near Y t
  · simp [far,h,sq_nonneg]
  rw [far,Set.indicator_of_mem (Set.mem_compl h),mul_one]
  change ¬ |Y (ω (left i)) - Y (ω (right i))| ≤ t at h
  rw [sq_le_sq, abs_of_nonneg ht]
  exact (lt_of_not_ge h).le

theorem dispersion_lower (Y : Z → ℝ) (ω : Fin n → Z) (t : ℝ) (ht : 0 ≤ t) (hn : 2 ≤ n)
    (h : ((n/2:ℕ):ℝ)/4 ≤ ∑ i : Fin (n/2), far Y t (pair i ω)) :
    t^2/24 ≤ dispersion (Y ∘ ω) := by
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [mul_sum] at hh
  have he := hh.trans ((sum_le_sum fun i _ => separated_cost Y ω t ht i).trans
    (pair_cost (Y ∘ ω) (average (Y ∘ ω))))
  have ha : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 3*(n/2))
  rw [dispersion, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg t)]

variable [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {I X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
  {D : Design I X W Z} {B : ℝ}

theorem variance_failure (F : D.ConditionalDensity μ B) (hb : 0 < B) (hn : 2 ≤ n) :
    (iid μ n).real {ω | (width B)^2/24 ≤ dispersion (D.Y ∘ ω)}ᶜ ≤ 4/((n/2:ℕ):ℝ) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (separated_count F hb hn)
  exact fun ω h => lt_of_not_ge fun hi => h
    (dispersion_lower D.Y ω _ (by unfold width; positivity) hn hi)

end AHT.Regularization
