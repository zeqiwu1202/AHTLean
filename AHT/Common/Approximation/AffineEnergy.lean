import AHT.Common.Approximation.AffineFourier

/-! Bessel norms of affine pullbacks for real nonnegative orders. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Examples FourierSpace FourierTransform
noncomputable section
namespace AHT.Common.Approximation.Affine
variable {d : ℕ} (L : Euclidean d ≃L[ℝ] Euclidean d) (a : Euclidean d)
    (F : Coeff d) {p : ℝ}

def multiplier (p : ℝ) := (1+‖L.toContinuousLinearMap‖^2)^p * (jac L).toReal^2

def loss (p : ℝ) := √(multiplier L p * (jac L.symm).toReal)

theorem density_bound (hp : 0 ≤ p) :
    ∀ᵐ ξ ∂volume, Fourier.energy p (rescale L a F) ξ ≤
      multiplier L p * Fourier.energy p F (L.symm ξ) := by
  filter_upwards [rescale_norm L a F] with x hx
  have hl : ‖x‖ ≤ ‖L.toContinuousLinearMap‖ * ‖L.symm x‖ := by
    simpa using L.toContinuousLinearMap.le_opNorm (L.symm x)
  have ht : 1 + ‖x‖^2 ≤ (1+‖L.toContinuousLinearMap‖^2)*(1+‖L.symm x‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hl 2
    rw [mul_pow] at h
    nlinarith [sq_nonneg ‖L.toContinuousLinearMap‖,sq_nonneg ‖L.symm x‖]
  unfold Fourier.energy multiplier
  rw [hx]
  apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ht hp)
    (sq_nonneg _)).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem rescale_bound (hp : 0 ≤ p) (hI : Integrable (Fourier.energy p F)) :
    Integrable (Fourier.energy p (rescale L a F)) ∧
      sobolev p (rescale L a F) ≤ loss L p * sobolev p F := by
  have hi := ((transport L.symm).integrable_comp_of_integrable
    (hI.smul_measure (jac_ne L.symm))).const_mul (multiplier L p)
  have hb := density_bound L a F hp
  constructor
  · have hc : Continuous (fun x : Euclidean d => (1 + ‖x‖ ^ 2) ^ p) :=
      (show Continuous (fun x : Euclidean d => (1:ℝ) + ‖x‖^2) by fun_prop).rpow_const
        (fun _ => Or.inl (by positivity))
    exact hi.mono_nonneg (hc.aestronglyMeasurable.mul
      ((Lp.memLp _).aestronglyMeasurable.norm.pow 2))
      (Filter.Eventually.of_forall (energy_nn _ _)) hb
  have he := integral_mono_of_nonneg (Filter.Eventually.of_forall
    (energy_nn p (⇑(rescale L a F)))) hi hb
  simp only [Function.comp_apply] at he
  rw [integral_const_mul,(transport L.symm).integral_comp
    L.symm.toHomeomorph.measurableEmbedding (Fourier.energy p F),integral_smul_measure,
    smul_eq_mul,← mul_assoc] at he
  apply (Real.sqrt_le_sqrt he).trans_eq
  have h₀ : 0 ≤ multiplier L p := by unfold multiplier; positivity
  rw [Real.sqrt_mul (by positivity)]
  rfl

end AHT.Common.Approximation.Affine
