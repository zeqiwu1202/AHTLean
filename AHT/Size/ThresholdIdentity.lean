import AHT.Size.ThresholdWeight
import AHT.Size.Observable

/-! # The two centered vector statistics from the threshold lemma -/

open MeasureTheory Finset Real
noncomputable section
namespace AHT.Size.Row

open Threshold
variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}
  {r : Row H X W Z n} {g : Grid} {i : ℕ} {B C : ℝ}

theorem centered_sum {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hn : 0 < n) (x : Fin n → V) (m : V) :
    (n:ℝ)⁻¹ • ∑ i, (x i - m) = Transfer.avg x - m := by
  rw [Transfer.avg, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

theorem vector_identity (r : Row H X W Z n) (i : ℕ) (hn : 0 < n) (ω : Space Z n) (h : H) :
    ‖r.mu i h - r.muHat i ω h‖ =
      ‖Empirical.vectorDev r.D r.P ((r.slot i).z ∘ r.D.w) (original ω) h‖ := by
  rw [norm_sub_rev, Empirical.vectorDev, centered_sum hn]
  rfl

theorem Valid.scalar_identity (a : r.Valid g i B C) (hn : 0 < n) (ω : Space Z n) (h : H) :
    |r.empWeighted i h ω - r.weighted i h| =
      ‖Empirical.vectorDev r.D r.P (r.normalized i) (original ω) h‖ * r.scale i := by
  have hs := a.scale_pos
  have he (z : Z) : r.D.score h z • r.normalized i z =
      (r.D.score h z * r.leverage i z / r.scale i) • e := by
    rw [normalized, smul_smul, mul_div_assoc]
  simp only [Empirical.vectorDev, he]
  rw [centered_sum hn, integral_smul_const, integral_div, Transfer.avg, ← sum_smul, smul_smul,
    ← sum_div, ← sub_smul, norm_smul, unit, mul_one, Real.norm_eq_abs]
  have hh (x y : ℝ) :
      |x / n - y| = |(n:ℝ)⁻¹ * (x / r.scale i) - y / r.scale i| * r.scale i := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hs, div_mul_cancel₀ _ hs.ne',
      inv_mul_eq_div]
  exact hh _ _

theorem Valid.basis_bound (a : r.Valid g i B C)
    (hK : (g.law n i).s ^ 2 ≤ (r.slot i).K)
    (z : Z) : ‖(r.slot i).z (r.D.w z)‖ ≤ (√B + B) * √((r.slot i).K : ℝ) := by
  have hs := (g.law n i).spos
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans a.envelope) (pow_pos hs _)
  have he := sqrt_le_sqrt (a.envelope.trans (mul_le_mul_of_nonneg_left hK hb))
  rw [sqrt_sq_eq_abs, sqrt_mul hb] at he
  refine (a.bounded _).trans ((le_abs_self _).trans (he.trans ?_))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (sqrt_nonneg _)

end AHT.Size.Row
