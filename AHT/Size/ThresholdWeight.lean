import AHT.Size.ThresholdRate

/-! # Normalizing the one-dimensional diagonal weight in Lemma B.11 -/

open Filter Real MeasureTheory Finset
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

namespace Threshold

def e : Coords 1 := EuclideanSpace.single (0 : Fin 1) 1

theorem unit : ‖e‖ = 1 := by simp [e]

theorem unit_inner (v : Coords 1) : ⟪v,e⟫^2 = ‖v‖^2 := by
  rw [e, EuclideanSpace.inner_single_right, EuclideanSpace.norm_sq_eq]
  simp

theorem rms {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {f : Z → ℝ} {J M : ℝ} (hm : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (ht : (∫ z, f z ∂μ) = J) :
    J ≤ √(∫ z, f z ^ 2 ∂μ) ∧ √(∫ z, f z ^ 2 ∂μ) ≤ M := by
  have hi : Integrable f μ := (integrable_const M).mono' hm.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hu (z : Z) : f z ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  have hi' : Integrable (fun z => f z ^ 2) μ :=
    (integrable_const (M^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hu z)
  have hp : J^2 ≤ ∫ z, f z^2 ∂μ := by
    have hx : 0 ≤ ∫ z, f z^2 - 2 * J * f z + J^2 ∂μ :=
      integral_nonneg fun z => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (f z - J)]
    have hh : Integrable (fun z => f z^2 - 2 * J * f z) μ := hi'.sub (hi.const_mul _)
    rw [integral_add hh (integrable_const _),
      integral_sub hi' (hi.const_mul _), integral_const_mul, ht, integral_const,
      probReal_univ, one_smul] at hx
    linarith
  have hx := integral_mono hi' (integrable_const _) hu
  rw [integral_const, probReal_univ, one_smul] at hx
  have hn := (show (0 : ℝ) ≤ ∫ z, |f z| ∂μ from integral_nonneg fun z => abs_nonneg _).trans
    (integral_mono hi.abs (integrable_const M) hb)
  rw [integral_const, probReal_univ, one_smul] at hn
  exact ⟨le_sqrt_of_sq_le hp, (sqrt_le_iff.mpr ⟨hn,hx⟩)⟩

end Threshold

variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}
  {r : Row H X W Z n} {g : Grid} {i : ℕ} {B C : ℝ}

namespace Row

open Threshold

def scale (r : Row H X W Z n) (i : ℕ) := √(∫ z, r.leverage i z ^ 2 ∂r.P)

def normalized (r : Row H X W Z n) (i : ℕ) (z : Z) :=
  (r.leverage i z / r.scale i) • e

theorem meas_leverage (r : Row H X W Z n) (i : ℕ) :
    Measurable[r.D.info] (r.leverage i) :=
  (show Measurable (fun y : Coords (r.slot i).J => ‖y‖^2) by fun_prop).comp
    (((r.slot i).A.continuous.measurable.comp (r.slot i).meas).comp (Measurable.of_comap_le le_rfl))

theorem meas_normalized (r : Row H X W Z n) (i : ℕ) :
    StronglyMeasurable[r.D.info] (r.normalized i) :=
  (((r.meas_leverage i).div measurable_const).smul measurable_const).stronglyMeasurable

namespace Valid

theorem scale_bounds (a : r.Valid g i B C) :
    (g.law n i).s ^ 2 ≤ r.scale i ∧ r.scale i ≤ B * (g.law n i).s ^ 2 :=
  rms ((r.meas_leverage i).mono r.D.info_le le_rfl) a.leverage_bound a.projected.trace

theorem scale_pos (a : r.Valid g i B C) : 0 < r.scale i :=
  (pow_pos (g.law n i).spos 2).trans_le a.scale_bounds.1

theorem normalized_bound (a : r.Valid g i B C) (z : Z) :
    ‖r.normalized i z‖ ≤ B := by
  rw [normalized, norm_smul, Real.norm_eq_abs, unit, mul_one, abs_div, abs_of_pos a.scale_pos,
    div_le_iff₀ a.scale_pos]
  have hs := (g.law n i).spos
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((sq_nonneg _).trans a.envelope) (pow_pos hs _)
  exact (a.leverage_bound z).trans (mul_le_mul_of_nonneg_left a.scale_bounds.1 hb)

theorem normalized_iso (a : r.Valid g i B C) (v : Coords 1) :
    (∫ z, ⟪v,r.normalized i z⟫ ^ 2 ∂r.P) = ‖v‖ ^ 2 := by
  simp only [normalized, real_inner_smul_right, mul_pow, div_pow, unit_inner,
    integral_mul_const, integral_div]
  have he : r.scale i ^ 2 = ∫ z, r.leverage i z ^ 2 ∂r.P :=
    sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [← he, div_self (pow_pos a.scale_pos 2).ne', one_mul]

end Valid
end Row
end AHT.Size
