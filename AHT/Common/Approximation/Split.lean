import AHT.Common.Approximation.Derivatives
import AHT.Common.Approximation.Interpolation

/-! Split the spectrum at inverse grid size R. The high frequencies
contribute a small L² remainder, and the low frequencies have bounded
derivatives of every order. -/
open FourierTransform MeasureTheory Real AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Spline AHT.Examples Metric
open scoped RealInnerProductSpace
noncomputable section

namespace AHT.Common.Approximation
variable {d k : ℕ} {F : Euclidean d → ℂ} {R s : ℝ}

def low (R : ℝ) (F : Euclidean d → ℂ) := (closedBall 0 R).indicator F
def high (R : ℝ) (F : Euclidean d → ℂ) := (closedBall 0 R)ᶜ.indicator F

theorem finite_band (R : ℝ) (h : MemLp F 2) : Integrable (low R F) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    ((h.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _))

theorem split (R : ℝ) (F : Euclidean d → ℂ) : low R F + high R F = F := by
  ext x
  by_cases h : x ∈ closedBall 0 R <;> simp [low,high,h]

def sample (F : Euclidean d → ℂ) (h : Integrable F) : C(Point d,ℝ) :=
  ⟨fromFreq F,fromFreq_continuous h⟩

def signal (F : Euclidean d → ℂ) (h : Integrable F) := cubeRep d (sample F h)

theorem low_moments (hR : 0 < R) (h : MemLp F 2) : moments (low R F) := by
  intro n
  have hi := finite_band R h
  have h₀ := hi.aestronglyMeasurable
  apply (hi.norm.const_mul (R ^ n)).mono_nonneg
    ((continuous_norm.pow n).aestronglyMeasurable.mul h₀.norm)
    (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (norm_nonneg _))
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply]
  by_cases hx : x ∈ closedBall 0 R
  · rw [low,Set.indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hx) n) (norm_nonneg _)
  rw [low,Set.indicator_of_notMem hx,norm_zero,mul_zero]
  positivity

private theorem radius_bound {t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (t^s)^2 ≤ (1+t^2)^s := by
  rw [← Real.rpow_mul_natCast ht, mul_comm,Real.rpow_natCast_mul ht]
  exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) hs

theorem low_weight (hR : 0 < R) (hs : 0 ≤ s) (hk : s ≤ k) (x : Euclidean d) :
    (‖x‖^k * ‖low R F x‖)^2 ≤ (R ^ ((k:ℝ)-s))^2 * Fourier.energy s F x := by
  by_cases hx : x ∈ closedBall 0 R
  · rw [low,Set.indicator_of_mem hx,Fourier.energy,mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have he : ‖x‖^k = ‖x‖^((k:ℝ)-s) * ‖x‖^s := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hk) hs,
        sub_add_cancel, Real.rpow_natCast]
    rw [he,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)
        (sub_nonneg.mpr hk)) 2)
      (radius_bound (norm_nonneg _) hs) (sq_nonneg _) (sq_nonneg _)
  rw [low,Set.indicator_of_notMem hx,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (energy_nn _ _ _)

theorem high_weight (hR : 0 < R) (hs : 0 ≤ s) (x : Euclidean d) :
    ‖high R F x‖^2 ≤ (R ^ (-s))^2 * Fourier.energy s F x := by
  by_cases hx : x ∈ closedBall 0 R
  · rw [high,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (energy_nn _ _ _)
  rw [high,Set.indicator_of_mem hx,Fourier.energy,← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  rw [Real.rpow_neg hR.le,inv_pow,one_le_inv_mul₀ (by positivity)]
  apply le_trans _ (radius_bound (norm_nonneg _) hs)
  exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hR.le
    (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)) hs) 2

end AHT.Common.Approximation
