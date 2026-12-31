import AHT.Common.Approximation.Plancherel

/-! Directional L² bounds for the inverse transform, from the
multipliers on the frequency side. -/
open FourierTransform MeasureTheory Real AHT.LowerBound.Bump
open AHT.Common.Support VectorFourier
open scoped ContDiff
noncomputable section

namespace AHT.Common.Approximation
variable {d : ℕ} {F : Euclidean d → ℂ}

def moments (F : Euclidean d → ℂ) :=
  ∀ n : ℕ, Integrable fun x => ‖x‖ ^ n * ‖F x‖

theorem smooth (h : moments F) : ContDiff ℝ ∞ (fromFreq F) :=
  Complex.reCLM.contDiff.comp ((Real.contDiff_fourier (N := ⊤) (f := F)
    (fun n _ => h n)).comp (-(coordinates d).symm.toContinuousLinearMap).contDiff)

def direction (k : ℕ) (i : Fin d) (f : Point d → ℝ) (x : Point d) :=
  iteratedFDeriv ℝ k f x (fun _ => coordinates d (basis i))

def symbol (k : ℕ) (i : Fin d) (F : Euclidean d → ℂ) (ξ : Euclidean d) :=
  fourierPowSMulRight (innerSL ℝ) F ξ k (fun _ => -basis i)

theorem symbol_L1 (h : Integrable F) (hm : moments F) (k : ℕ) (i : Fin d) :
    Integrable (symbol k i F) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euclidean d) ℂ
    (fun _ => -basis i)).integrable_comp
    (integrable_fourierPowSMulRight (innerSL ℝ) (hm k) h.aestronglyMeasurable)

theorem symbol_bound (k : ℕ) (i : Fin d) (ξ : Euclidean d) :
    ‖symbol k i F ξ‖ ≤ (2*π)^k * (‖ξ‖^k * ‖F ξ‖) := by
  unfold symbol
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans
  simp [basis]
  apply (norm_fourierPowSMulRight_le _ _ _ _).trans
  rw [← mul_assoc]
  gcongr ?_ ^ k * _ * _
  exact mul_le_of_le_one_right (by positivity) (norm_innerSL_le ℝ)

theorem differentiate (h : Integrable F) (hm : moments F) (k : ℕ) (i : Fin d) :
    direction k i (fromFreq F) = fromFreq (symbol k i F) := by
  let L := -(coordinates d).symm.toContinuousLinearMap
  have hv : ContDiff ℝ k (𝓕 F) :=
    Real.contDiff_fourier (N := k) (f := F) (fun n _ => hm n)
  ext x
  change iteratedFDeriv ℝ k (Complex.reCLM ∘ (𝓕 F ∘ L)) x
    (fun _ => coordinates d (basis i)) = _
  rw [Complex.reCLM.iteratedFDeriv_comp_left (hv.comp L.contDiff).contDiffAt le_rfl]
  change (iteratedFDeriv ℝ k (𝓕 F ∘ L) x (fun _ => coordinates d (basis i))).re = _
  rw [L.iteratedFDeriv_comp_right hv _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Real.iteratedFDeriv_fourier (N := k) (f := F) (fun n _ => hm n)
      h.aestronglyMeasurable le_rfl,
    Real.fourier_continuousMultilinearMap_apply
      (integrable_fourierPowSMulRight (innerSL ℝ) (hm k) h.aestronglyMeasurable)]
  simp only [L,ContinuousLinearMap.neg_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem derivative_bound (h : Integrable F) (hm : moments F) {k : ℕ} {H : Euclidean d → ℝ}
    (hH : Integrable H) (hb : ∀ ξ, (‖ξ‖^k * ‖F ξ‖)^2 ≤ H ξ) (i : Fin d) :
    √(∫ x, direction k i (fromFreq F) x ^ 2 ∂uniformCube d) ≤
      (2*π)^k * √(∫ ξ, H ξ) := by
  have h₁ := symbol_L1 h hm k i
  have hI := hH.const_mul ((((2:ℝ)*π)^k)^2)
  have hB : ∀ᵐ ξ ∂volume, ‖symbol k i F ξ‖^2 ≤ ((2*π)^k)^2 * H ξ :=
    Filter.Eventually.of_forall fun ξ => by
      apply (pow_le_pow_left₀ (norm_nonneg _) (symbol_bound k i ξ) 2).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hb ξ) (by positivity)
  have h₂ : MemLp (symbol k i F) 2 := by
    rw [memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable]
    exact hI.mono_nonneg (h₁.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hB
  have hi := (on_cube h₁ h₂).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hI hB)
  rw [integral_const_mul] at hi
  rw [differentiate h hm]
  exact (Real.sqrt_le_sqrt hi).trans_eq (by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)])

end AHT.Common.Approximation
