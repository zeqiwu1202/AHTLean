import AHT.LowerBound.FourierSpace

/-! For a smooth compact extension the weighted Fourier transform has
exactly the norm used in the scaling proof. Inversion holds pointwise. -/
noncomputable section
open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff
namespace AHT.LowerBound.FourierSpace
open Bump

variable {d : ℕ} {p : ℝ} {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hd : 0 < d) (hp : (d:ℝ) < 2*p)

def weighted (p : ℝ) (g : 𝓢(Euclidean d, ℂ)) (x : Euclidean d) :=
  weight (p/2) x • 𝓕 g x

theorem weighted_sq (p : ℝ) (x : Euclidean d) :
    ‖weighted p (toSchwartz hf hc) x‖^2 = weight p x * spectral f x := by
  rw [weighted,norm_smul,mul_pow,spectral_eq hf hc,Real.norm_eq_abs,sq_abs,
    weight,weight,← Real.rpow_mul_natCast (by positivity)]
  push_cast
  ring_nf

include hd hp in
theorem weighted_mem : MemLp (weighted p (toSchwartz hf hc)) 2 volume := by
  have ha : Continuous (weight (p/2) : Euclidean d → ℝ) :=
    (show Continuous (fun x : Euclidean d => (1:ℝ) + ‖x‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  have hm : Continuous (weighted p (toSchwartz hf hc)) :=
    ha.smul (𝓕 (toSchwartz hf hc) : 𝓢(Euclidean d, ℂ)).continuous
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp_rw [weighted_sq hf hc]
  exact (weighted_energy hf hc hd (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ p)
    (Nat.le_ceil p) le_rfl).1

def coefficients : Coeff d := (weighted_mem hf hc hd hp).toLp _

theorem coefficients_norm : ‖coefficients hf hc hd hp‖ = fourierNorm p f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (fourierNorm_nonneg p f)).mp
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,fourierNorm_sq]
  apply integral_congr_ae
  filter_upwards [(weighted_mem hf hc hd hp).coeFn_toLp] with x hx
  rw [coefficients,hx,real_inner_self_eq_norm_sq,weighted_sq hf hc]

theorem inverse_coefficients :
    ⇑(transform hp (coefficients hf hc hd hp)) =ᵐ[volume] ⇑(𝓕 (toSchwartz hf hc) : 𝓢(Euclidean d, ℂ)) := by
  refine (Lp.coeFn_lpSMul (inverseWeight hp) (coefficients hf hc hd hp)).trans ?_
  filter_upwards [(weight_mem hp).coeFn_toLp,(weighted_mem hf hc hd hp).coeFn_toLp] with x hx hy
  rw [Pi.smul_apply',inverseWeight,coefficients,hx,hy,weighted,smul_smul,weight,weight,
    ← Real.rpow_add (by positivity)]
  ring_nf
  simp

theorem smooth_value : value hp (coefficients hf hc hd hp) = f := by
  funext x
  let y := (coordinates d).symm x
  change (𝓕 (⇑(transform hp (coefficients hf hc hd hp))) (-y)).re = f x
  rw [Real.fourier_congr_ae (inverse_coefficients hf hc hd hp),← Real.fourierInv_eq_fourier_neg,
    ← fourierInv_coe,fourierInv_fourier_eq]
  rfl

end AHT.LowerBound.FourierSpace
