import AHT.Common.Approximation.Representation

/-! The integer-order tensor spline estimate implies the full range
of real approximation orders, also below the pointwise embedding
threshold. Only the integer estimate is imported as a hypothesis. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Spline AHT.Examples FourierSpace
open scoped ContDiff
noncomputable section

namespace AHT.Common.Approximation
variable {d κ : ℕ} {F : Coeff d} {f : CubeL2 d} {R s p : ℝ}

/-- Sande, Manni and Speleers (2020), Corollary 5 and Example 13,
maximally smooth tensor splines on an equal dyadic partition of
the unit cube in positive dimension and degree κ ≥ 1, order κ+1. The usual truncated-power basis is used
for each spline factor. We need only the smooth real input case. -/
def Sande (κ d : ℕ) [NeZero κ] [NeZero d] : Prop :=
  ∀ (q : ℕ) (u : C(Point d,ℝ)), ContDiff ℝ ∞ u →
    ∃ v ∈ dyadic κ d q, ‖cubeRep d u - v‖ ≤ ((1/scale q)/π)^(κ+1) *
      ∑ i : Fin d, √(∫ x, direction (κ+1) i u x ^ 2 ∂uniformCube d)

private theorem cancel_mesh (k : ℕ) (s : ℝ) (hR : 0 < R) :
    ((1/R)/π)^k * (2*π)^k * R^((k:ℝ)-s) = 2^k * R^(-s) := by
  rw [← mul_pow,show (1/R)/π * (2*π) = 2/R by field_simp,
    div_pow,sub_eq_add_neg,Real.rpow_add hR,Real.rpow_natCast]
  field_simp

theorem low_derivative (hR : 0 < R) (hs : 0 ≤ s) (hk : s ≤ (κ:ℝ))
    (hI : Integrable (Fourier.energy s F)) (i : Fin d) :
    √(∫ x, direction κ i (fromFreq (low R F)) x ^ 2 ∂uniformCube d) ≤
      (2*π)^κ * (R^((κ:ℝ)-s) * sobolev s F) := by
  have h := derivative_bound (finite_band R (Lp.memLp F)) (low_moments hR (Lp.memLp F))
    (hI.const_mul ((R^((κ:ℝ)-s))^2)) (low_weight hR hs hk) i
  rw [integral_const_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at h
  exact h

theorem dyadic_error [NeZero κ] [NeZero d] (hS : Sande κ d) (hs : 0 ≤ s) (hk : s ≤ (κ:ℝ)+1)
    (hf : Represents F f) (hI : Integrable (Fourier.energy s F)) (q : ℕ) :
    ∃ v ∈ dyadic κ d q,
      ‖f-v‖ ≤ (1+(d:ℝ)*2^(κ+1)) * scale q^(-s) * sobolev s F := by
  have hR := scale_pos q
  let u := sample _ (finite_band (scale q) (Lp.memLp F))
  obtain ⟨v,hv,he⟩ := hS q u (smooth (low_moments hR (Lp.memLp F)))
  have hk' : s ≤ ((κ+1:ℕ):ℝ) := by push_cast; exact hk
  have hu : ‖cubeRep d u - v‖ ≤ (d:ℝ)*2^(κ+1)*scale q^(-s)*sobolev s F := by
    apply he.trans
    apply (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        low_derivative hR hs hk' hI i)) (by positivity)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h := cancel_mesh (κ+1) s hR
    linear_combination (d:ℝ) * sobolev s F * h
  refine ⟨v,hv,(show ‖f-v‖ ≤ ‖f-cubeRep d u‖ + ‖cubeRep d u-v‖ by
    simpa only [dist_eq_norm] using dist_triangle f (cubeRep d u) v).trans ?_⟩
  have hh : ‖f-cubeRep d u‖ ≤ scale q^(-s) * sobolev s F := high_bound hR hs hf hI
  exact (add_le_add hh hu).trans_eq (by ring)

end AHT.Common.Approximation
