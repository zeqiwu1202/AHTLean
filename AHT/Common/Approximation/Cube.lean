import AHT.Common.Approximation.Extension

/-! BRS sieve approximation in Proposition A.1, Step 10. A multiplicative
error factor is allowed for use with nonuniform observation laws. -/
open MeasureTheory Real AHT.LowerBound
open AHT.Common.Support AHT.Common.Spline
noncomputable section

namespace AHT.Common.Approximation
variable {κ d : ℕ} {p w A : ℝ} [NeZero d] [NeZero κ] (o : BRS.Order κ d)

theorem weak_order (hS : Sande κ d) (he : Extension d p) (hp : 0 < p)
    (M : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ f : CubeL2 d, InBall p M f →
      ∃ y : BRS.Coords n,
        A * ‖f - (brs o).frame n y‖ ≤ (1/2:ℝ)*‖f‖ + C*(n:ℝ)^(-(p/d)) := by
  by_cases hk : p ≤ (κ:ℝ)+1
  · obtain ⟨B,hB,h⟩ := full_order o hS hp.le hk M
    refine ⟨A*B,by positivity,?_⟩
    intro n hn f hf
    obtain ⟨y,hy⟩ := h n hn f hf
    refine ⟨y,(mul_le_mul_of_nonneg_left hy hA).trans ?_⟩
    rw [← mul_assoc]
    exact le_add_of_nonneg_left (by positivity)
  have hr := lt_of_not_ge hk
  obtain ⟨B,hB,h⟩ := low_degree o hS he hp hr M
  have hθ : 0 < ((κ:ℝ)+1)/p := by positivity
  have hθ' := (div_lt_one hp).mpr hr
  obtain ⟨C,hC,hy⟩ := young (mul_nonneg hA hB) hθ hθ'.le
  refine ⟨C,hC,?_⟩
  intro n hn f hf
  obtain ⟨y,hy'⟩ := h n hn f hf
  have h' := hy ‖f‖ ((n:ℝ)^(-(p/d))) (norm_nonneg _) (by positivity)
  rw [← Real.rpow_mul (by positivity),
    show -(p/d) * (((κ:ℝ)+1)/p) = -(((κ:ℝ)+1)/d) by field_simp] at h'
  refine ⟨y,(mul_le_mul_of_nonneg_left hy' hA).trans ?_⟩
  simpa only [mul_assoc] using h'

theorem cubeApprox (hp : (d:ℝ) < 2*(d*w)) (hs : Sande κ d) (he : Rychkov hp) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ CubeApprox (brs o) hp M C := by
  have hd := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos d)
  obtain ⟨C,hC,h⟩ := weak_order o hs (Rychkov.extension he) (by linarith) M zero_le_one
  refine ⟨C,hC,?_⟩
  intro n hn e he' f hf
  simpa only [one_mul,mul_div_cancel_left₀ _ hd.ne'] using h n hn f (cube_ball he' hf)

end AHT.Common.Approximation
