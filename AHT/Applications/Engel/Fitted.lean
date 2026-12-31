import AHT.Applications.Engel.Tail

/-! A joint norm bound with the actual, unequal annual sample sizes. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel
open Real
variable {T E : Type} [Fintype T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : T → ℕ)

def criterion (f : T → E) := ∑ t, ‖f t‖^2 / (n t:ℝ)

def coefSize (c : T → E) := ∑ t, (n t:ℝ) * ‖c t‖^2

theorem fitted_lower (hn : ∀ t, 0 < n t) (f c : T → E) {Q : ℝ} (hQ : criterion n f ≤ Q) :
    -√(Q * coefSize n c) ≤ ∑ t, ⟪c t,f t⟫ := by
  let a := fun t => ‖f t‖ / √(n t:ℝ)
  let b := fun t => √(n t:ℝ) * ‖c t‖
  have ha : ∑ t, a t ^ 2 = criterion n f := by
    simp only [criterion,a,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hb : ∑ t, b t ^ 2 = coefSize n c := by
    simp only [coefSize,b,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [neg_le]
  calc
    _ = ∑ t, -⟪c t,f t⟫ := (Finset.sum_neg_distrib _).symm
    _ ≤ ∑ t, a t * b t := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hp : 0 < (n t:ℝ) := Nat.cast_pos.mpr (hn t)
      exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans_eq
        (by unfold a b; field_simp)
    _ ≤ √(∑ t, a t ^ 2) * √(∑ t, b t ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      rw [← sqrt_mul (by positivity),ha,hb]
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right hQ (by unfold coefSize; positivity))

end AHT.Applications.Engel
