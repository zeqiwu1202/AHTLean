import AHT.Applications.Engel.Fitted

/-! Quantile diagonal bounds in Appendix H, including exactness at the median.
The fitted-value inequality holds for arbitrary coefficient vectors. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Quantile
open Real
variable {T E : Type} [Fintype T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : T → ℕ} (z : ∀ t, Fin (n t) → E) (y : ∀ t, Fin (n t) → Bool)
  (τ : ℝ)

def weight (t : T) (i : Fin (n t)) := ‖z t i‖^2 / (n t:ℝ)

def mass := ∑ t, ∑ i, weight z t i

def score (t : T) (i : Fin (n t)) := (if y t i then 1 else 0) - τ

def moment (t : T) := ∑ i, score y τ t i • z t i

def diag := ∑ t, ∑ i, weight z t i * score y τ t i ^ 2

def residual (c : T → E) (t : T) (i : Fin (n t)) :=
  (1-2*τ)*weight z t i - ⟪c t,z t i⟫

def remainder (c : T → E) :=
  ∑ t, ∑ i, min (-τ*residual z τ c t i) ((1-τ)*residual z τ c t i)

omit [InnerProductSpace ℝ E] in
theorem simple_bound :
    min (τ^2) ((1-τ)^2) * mass z ≤ diag z y τ := by
  simp only [mass,diag,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  cases hy : y t i <;> simp [score,hy]

omit [InnerProductSpace ℝ E] in
theorem median : diag z y (1/2) = 1/4 * mass z := by
  simp only [mass,diag,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  cases hy : y t i <;> simp [score,hy] <;> ring

theorem decomposition (c : T → E) :
    diag z y τ = τ*(1-τ)*mass z + (∑ t, ⟪c t,moment z y τ t⟫) +
      ∑ t, ∑ i, residual z τ c t i * score y τ t i := by
  simp only [diag,mass,moment,inner_sum,real_inner_smul_right,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  cases hy : y t i <;> simp [residual,score,hy] <;> ring

def improved (c : T → E) (Q : ℝ) :=
  τ*(1-τ)*mass z - √(Q*coefSize n c) + remainder z τ c

theorem sharpened (hn : ∀ t, 0 < n t) (c : T → E) {Q : ℝ}
    (hQ : criterion n (moment z y τ) ≤ Q) :
    improved z τ c Q ≤ diag z y τ := by
  rw [decomposition z y τ c,improved,sub_eq_add_neg]
  refine add_le_add (add_le_add le_rfl (fitted_lower n hn _ _ hQ)) ?_
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm (residual z τ c t i)]
  unfold score
  split
  · exact min_le_right _ _
  · rw [zero_sub]; exact min_le_left _ _

def bound (c : T → E) (Q : ℝ) :=
  max (min (τ^2) ((1-τ)^2) * mass z) (improved z τ c Q)

theorem diagonal_bound (hn : ∀ t, 0 < n t) (c : T → E) {Q : ℝ}
    (hQ : criterion n (moment z y τ) ≤ Q) : bound z τ c Q ≤ diag z y τ :=
  max_le (simple_bound z y τ) (sharpened z y τ hn c hQ)

end AHT.Applications.Engel.Quantile
