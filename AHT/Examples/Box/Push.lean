import AHT.Examples.Box.Volume

/-! A translated, linearly deformed function has a representative in
the same Sobolev scale. The bound depends only on the change of coordinates. -/
open MeasureTheory AHT.LowerBound Real
noncomputable section
namespace AHT.Examples.Box
open Bump FourierSpace Spectrum
variable {d : ℕ} {p : ℝ}

variable (e : Aut d) (z : Euclidean d) (F : Euclidean d → ℂ)

def push (ξ : Euclidean d) : ℂ :=
  jac e • (phase (e.symm ξ) z * F (e.symm ξ))

theorem push_at (ξ : Euclidean d) :
    push e z F (e ξ) = jac e • (phase ξ z * F ξ) := by simp [push]

theorem push_meas (hi : Integrable F volume) :
    AEStronglyMeasurable (push e z F) volume := by
  have ha : Measure.QuasiMeasurePreserving e.symm volume volume :=
    ⟨e.symm.continuous.measurable, by rw [map_volume]; exact Measure.smul_absolutelyContinuous⟩
  have ht : Continuous (fun ξ => phase (e.symm ξ) z) :=
    wave_continuous.comp (e.symm.continuous.inner (continuous_const (y := z)))
  exact (ht.aestronglyMeasurable.mul
    (hi.aestronglyMeasurable.comp_quasiMeasurePreserving ha)).const_smul (jac e)

theorem energy_at (hp : 0 ≤ p) (ξ : Euclidean d) :
    ‖Fourier.energy p (push e z F) (e ξ)‖ ≤
      (jac e ^ 2 * factor e p) * Fourier.energy p F ξ := by
  rw [Fourier.energy,push_at,norm_smul,norm_mul (phase ξ z),phase_norm,one_mul,
    norm_eq_abs (jac e),abs_of_pos (positive e),mul_pow,norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [Fourier.energy]
  refine (mul_le_mul_of_nonneg_right (weight e hp ξ) (by positivity :
    0 ≤ jac e ^ 2 * ‖F ξ‖^2)).trans_eq ?_
  unfold Bump.weight
  ring

theorem energy_int (hp : 0 ≤ p) (h : Integrable F volume)
    (hi : Integrable (Fourier.energy p F) volume) :
    Integrable (Fourier.energy p (push e z F)) volume := by
  have he : Continuous fun ξ => (1 + ‖e ξ‖^2)^p :=
    (show Continuous (fun ξ => (1:ℝ) + ‖e ξ‖^2) by fun_prop).rpow_const (fun _ => Or.inl (by positivity))
  have hf : AEStronglyMeasurable (fun ξ => push e z F (e ξ)) volume := by
    simp_rw [push_at]
    exact ((((phase_continuous (d := d)).comp (continuous_id'.prodMk (continuous_const (y := z)))).aestronglyMeasurable).mul
      h.aestronglyMeasurable).const_smul (jac e)
  rw [← int_iff e]
  exact (hi.const_mul (jac e ^ 2 * factor e p)).mono'
    (he.aestronglyMeasurable.mul (hf.norm.pow 2)) (.of_forall (energy_at e z F hp))

theorem energy_push (hp : 0 ≤ p) (h : Integrable F volume)
    (hi : Integrable (Fourier.energy p F) volume) :
    (∫ ξ, Fourier.energy p (push e z F) ξ) ≤
      (jac e * factor e p) * ∫ ξ, Fourier.energy p F ξ := by
  have he := (int_iff e).mpr (energy_int e z F hp h hi)
  have hb := integral_mono he (hi.const_mul (jac e ^ 2 * factor e p)) fun ξ =>
    (le_abs_self _).trans (energy_at e z F hp ξ)
  simp only [Function.comp_apply,change_var,smul_eq_mul,integral_const_mul] at hb
  rw [← mul_le_mul_iff_right₀ (positive e)]
  exact hb.trans_eq (by ring)

end AHT.Examples.Box
