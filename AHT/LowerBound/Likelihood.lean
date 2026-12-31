import AHT.LowerBound.BoundaryFamily

/-! The one-coordinate likelihood contribution. Its only nonzero values are
in the two unit-length tails, which both have strictly positive mass. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Response Design Bump

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : Model d J μ}

namespace BoundaryFamily
variable (F : BoundaryFamily P)

def slope (j : Fin J) (w : Point d) : ℝ :=
  P.ν * F.δ / (2*P.V) * (P.G.b j w - (∑ k, P.G.b k w)/J) +
    c₀ P.G.bound * P.ν * F.δ / (√J * P.V) * P.G.u (some j) w

private theorem coordinate_sum {θ φ : Fin J → ℝ} {j : Fin J} {t : ℝ}
    (hj : θ j - φ j = t) (he : ∀ i, i ≠ j → θ i = φ i) (v : Fin J → ℝ) :
    (∑ i, θ i * v i) - ∑ i, φ i * v i = t * v j := by
  rw [← sum_sub_distrib, sum_eq_single_of_mem j (mem_univ j)
      (fun k _ hk => by rw [he k hk, sub_self]), ← sub_mul, hj]

theorem affine_update [IsProbabilityMeasure μ] {θ φ : Fin J → ℝ} {j : Fin J} {t s s' : ℝ}
    {h g : X → ℝ} (hh : F.Trace θ s h) (hg : F.Trace φ s' g)
    (hj : θ j - φ j = t) (he : ∀ i, i ≠ j → θ i = φ i) (w : Point d) :
    P.avg h w = P.avg g w + t * F.slope j w := by
  have hm : mean θ - mean φ = t/J := by
    unfold mean
    rw [← sub_div]
    simpa using congrArg (fun z : ℝ => z / J) (coordinate_sum hj he (fun _ => 1))
  have hb := coordinate_sum hj he (fun i => P.G.b i w)
  have hu := coordinate_sum hj he (fun i => P.G.u (some i) w)
  rw [F.affine hh w, F.affine hg w, slope]
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [sub_eq_iff_eq_add.mp hm, sub_eq_iff_eq_add.mp hb, sub_eq_iff_eq_add.mp hu]
  ring

end BoundaryFamily

namespace Model
variable (P : Model d J μ) (g : X → ℝ) (x : X) (w : Point d)

def lo := cdf (P.H x w) P.τ P.c (P.avg g w) (-P.B)
def hi := 1 - cdf (P.H x w) P.τ P.c (P.avg g w) P.B

def U (D : Point d → ℝ) (y : ℝ) : ℝ :=
  (P.c * D w / P.hi g x w) * (right P.B).indicator 1 y -
    (P.c * D w / P.lo g x w) * (left P.B).indicator 1 y

theorem f_left {y : ℝ} (hy : y ∈ left P.B) : P.f g x w y = P.lo g x w := by
  have hc : y ∉ Set.Icc (-P.B) P.B := fun h => by linarith [hy.2, h.1]
  have hr : y ∉ right P.B := fun h => by linarith [hy.2, h.1, P.B₀]
  simp [f, density, lo, hc, hr, hy]

theorem f_right {y : ℝ} (hy : y ∈ right P.B) : P.f g x w y = P.hi g x w := by
  have hc : y ∉ Set.Icc (-P.B) P.B := fun h => by linarith [hy.1, h.2]
  have hl : y ∉ left P.B := fun h => by linarith [hy.1, h.2, P.B₀]
  simp [f, density, hi, hc, hl, hy]

theorem f_change {h : X → ℝ} {D : Point d → ℝ} {t : ℝ}
    (he : P.avg h w = P.avg g w + t * D w) (y : ℝ) :
    P.f h x w y = P.f g x w y + t * (P.c * D w) *
      ((right P.B).indicator 1 y - (left P.B).indicator 1 y) := by
  unfold f density cdf
  rw [he]
  ring

variable [IsProbabilityMeasure μ] {g}

theorem lo_lower (hg : P.Candidate g) : P.τ/2 ≤ P.lo g x w :=
  (cdf_tail_bounds P.τ₀ P.τ₁ P.V₀ P.C_pos (P.avg_bound hg w)
    (P.H_bound x w (show |-P.B| ≤ P.B by rw [abs_neg, abs_of_pos P.B₀]))).1

theorem hi_lower (hg : P.Candidate g) : (1-P.τ)/2 ≤ P.hi g x w :=
  (cdf_tail_bounds P.τ₀ P.τ₁ P.V₀ P.C_pos (P.avg_bound hg w)
    (P.H_bound x w (show |P.B| ≤ P.B by rw [abs_of_pos P.B₀]))).2

theorem lo_pos (hg : P.Candidate g) : 0 < P.lo g x w :=
  lt_of_lt_of_le (by linarith [P.τ₀]) (P.lo_lower x w hg)

theorem hi_pos (hg : P.Candidate g) : 0 < P.hi g x w :=
  lt_of_lt_of_le (by linarith [P.τ₁]) (P.hi_lower x w hg)

theorem U_cancel (hg : P.Candidate g) (D : Point d → ℝ) (y : ℝ) :
    P.U g x w D y * P.f g x w y =
      P.c * D w * ((right P.B).indicator 1 y - (left P.B).indicator 1 y) := by
  by_cases hl : y ∈ left P.B
  · have hr : y ∉ right P.B := fun h => by linarith [hl.2, h.1, P.B₀]
    rw [P.f_left g x w hl]
    have h := P.lo_pos x w hg
    simp [U, hl, hr, h.ne']
  by_cases hr : y ∈ right P.B
  · rw [P.f_right g x w hr]
    have h := P.hi_pos x w hg
    simp [U, hl, hr, h.ne']
  simp [U, hl, hr]

theorem likelihood (hg : P.Candidate g) {h : X → ℝ} {D : Point d → ℝ} {t : ℝ}
    (he : P.avg h w = P.avg g w + t * D w) (y : ℝ) :
    P.f h x w y = (1 + t * P.U g x w D y) * P.f g x w y := by
  rw [P.f_change g x w he, add_mul, one_mul, mul_assoc t (P.U g x w D y), P.U_cancel x w hg]
  ring

theorem yKernel_integral (hg : P.Candidate g) (q : ℝ → ℝ) :
    ∫ y, q y ∂P.yKernel g (w,x) = ∫ y, q y * P.f g x w y := by
  have hm := (P.response_probability g x w).1.aemeasurable
  rw [P.yKernel_apply hg, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [ENNReal.toReal_ofReal (P.response_bounds hg x w y).1, smul_eq_mul, mul_comm]

private theorem tail_integrable (a b : ℝ) :
    Integrable ((Set.Icc a b).indicator (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

theorem U_mean (hg : P.Candidate g) (D : Point d → ℝ) :
    ∫ y, P.U g x w D y ∂P.yKernel g (w,x) = 0 := by
  rw [P.yKernel_integral x w hg]
  simp only [P.U_cancel x w hg, integral_const_mul]
  have hl : Integrable ((left P.B).indicator (1 : ℝ → ℝ)) volume := tail_integrable _ _
  have hr : Integrable ((right P.B).indicator (1 : ℝ → ℝ)) volume := tail_integrable _ _
  rw [integral_sub hr hl,
    integral_indicator_one (show MeasurableSet (right P.B) from measurableSet_Icc),
    integral_indicator_one (show MeasurableSet (left P.B) from measurableSet_Icc),
    right_volume, left_volume, sub_self, mul_zero]

theorem U_sq_cancel (hg : P.Candidate g) (D : Point d → ℝ) (y : ℝ) :
    P.U g x w D y ^ 2 * P.f g x w y =
      (P.c * D w)^2 / P.hi g x w * (right P.B).indicator 1 y +
      (P.c * D w)^2 / P.lo g x w * (left P.B).indicator 1 y := by
  rw [pow_two, mul_assoc, P.U_cancel x w hg]
  by_cases hl : y ∈ left P.B
  · have hr : y ∉ right P.B := fun h => by linarith [hl.2, h.1, P.B₀]
    simp [U, hl, hr]
    ring
  by_cases hr : y ∈ right P.B
  · simp [U, hl, hr]
    ring
  simp [U, hl, hr]

theorem U_sq (hg : P.Candidate g) (D : Point d → ℝ) :
    ∫ y, P.U g x w D y ^ 2 ∂P.yKernel g (w,x) =
      (P.c * D w)^2 * (1 / P.hi g x w + 1 / P.lo g x w) := by
  rw [P.yKernel_integral x w hg]
  simp only [P.U_sq_cancel x w hg]
  have hl : Integrable ((left P.B).indicator (1 : ℝ → ℝ)) volume := tail_integrable _ _
  have hr : Integrable ((right P.B).indicator (1 : ℝ → ℝ)) volume := tail_integrable _ _
  rw [integral_add (hr.const_mul _) (hl.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_indicator_one (show MeasurableSet (right P.B) from measurableSet_Icc),
    integral_indicator_one (show MeasurableSet (left P.B) from measurableSet_Icc),
    right_volume, left_volume]
  ring

theorem U_sq_bound (hg : P.Candidate g) (D : Point d → ℝ) :
    ∫ y, P.U g x w D y ^ 2 ∂P.yKernel g (w,x) ≤
      (P.c * D w)^2 * (2/(1-P.τ) + 2/P.τ) := by
  rw [P.U_sq x w hg]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add
  · rw [div_le_div_iff₀ (P.hi_pos x w hg) (sub_pos.mpr P.τ₁)]
    linarith [P.hi_lower x w hg]
  rw [div_le_div_iff₀ (P.lo_pos x w hg) P.τ₀]
  linarith [P.lo_lower x w hg]

end Model
end AHT.LowerBound
