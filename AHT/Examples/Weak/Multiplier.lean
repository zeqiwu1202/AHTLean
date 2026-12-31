import AHT.Examples.Weak.PlancherelLimit

/-! One derivative is square integrable as soon as the spectral
energy is finite at any order p ≥ 1. -/
open FourierTransform MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Approximation Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace
open Filter
noncomputable section
namespace AHT.Examples.Weak
open Slutsky FourierSpace

open VectorFourier
variable {d : ℕ} {F : Euclidean d → ℂ} {p : ℝ}

theorem symbol_L2 (hp : 1 ≤ p) (h : MemLp F 2)
    (hE : Integrable (Fourier.energy p F)) (i : Fin d) :
    MemLp (symbol 1 i F) 2 := by
  have hm : AEStronglyMeasurable (symbol 1 i F) volume := by
    have ha := h.aestronglyMeasurable
    unfold symbol
    simp only [fourierPowSMulRight_apply,Fin.prod_univ_one,pow_one]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply (hE.const_mul ((2*π)^2)).mono_nonneg (hm.norm.pow _)
    (.of_forall fun _ => sq_nonneg _)
  filter_upwards with ξ
  have ht := symbol_bound (F := F) 1 i ξ
  simp only [pow_one] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  rw [mul_pow,mul_pow ‖ξ‖,Fourier.energy]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (le_add_of_nonneg_left zero_le_one).trans
  exact Real.self_le_rpow_of_one_le (le_add_of_nonneg_right (sq_nonneg _)) hp

theorem truncate_symbol (R : ℝ) (i : Fin d) :
    low R (symbol 1 i F) = symbol 1 i (low R F) := by
  ext ξ
  by_cases h : ξ ∈ closedBall 0 R <;> simp [low,symbol,fourierPowSMulRight_apply,h]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {L : Y →L[ℝ] Point d} {u : Y}

theorem low_derivative (h : MemLp F 2) (i : Fin d) (hu : L u = coordinates d (basis i))
    {n : ℕ} (hn : 0 < n) :
    derivative (fromFreq (low n F) ∘ L) u = fromFreq (low n (symbol 1 i F)) ∘ L := by
  have hm := low_moments (show (0:ℝ) < n by positivity) h
  have hd := AHT.Common.Approximation.smooth hm
  rw [truncate_symbol,← differentiate (finite_band _ h) hm]
  ext x
  have he := ((hd.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [derivative,he,ContinuousLinearMap.comp_apply,hu,Function.comp_apply,
    direction,iteratedFDeriv_one_apply]

end AHT.Examples.Weak
