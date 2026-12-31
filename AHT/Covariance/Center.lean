import AHT.Covariance.Population

/-! Centering does not increase either directional second moment. -/
noncomputable section
open MeasureTheory InnerProductSpace ContinuousLinearMap
namespace AHT.Covariance
variable {Z E F : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    {X : Z → E} {Y : Z → F} {v : ℝ}

def deviation (μ : Measure Z) (X : Z → E) (Y : Z → F) (z : Z) :=
  observation X Y z - cross μ X Y

omit [IsProbabilityMeasure μ] in
theorem White.center_meas (h : White μ X v) (g : White μ Y v) :
    StronglyMeasurable (deviation μ X Y) :=
  (outer_meas h.meas g.meas).sub stronglyMeasurable_const

theorem White.center_bound (h : White μ X v) (g : White μ Y v) (z : Z) :
    ‖deviation μ X Y z‖ ≤ 2*v := by
  have hmean : ‖cross μ X Y‖ ≤ v := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono (h.outer_int g).norm (integrable_const v) (h.outer_bound g)
  exact (norm_sub_le _ _).trans ((add_le_add (h.outer_bound g z) hmean).trans_eq
    (two_mul _).symm)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem White.center_zero (h : White μ X v) (g : White μ Y v) :
    ∫ z, deviation μ X Y z ∂μ = 0 := by
  unfold deviation cross
  rw [integral_sub (h.outer_int g) (integrable_const _)]
  simp

omit [FiniteDimensional ℝ F] in
theorem White.action_sq (h : White μ X v) (g : White μ Y v) (x : E) :
    Integrable (fun z => ‖observation X Y z x‖^2) μ ∧
    ∫ z, ‖observation X Y z x‖^2 ∂μ ≤ v * ‖x‖^2 := by
  have hi : Integrable (fun z => v * inner ℝ (X z) x ^ 2) μ := by
    simp only [sq]; exact (h.bilinear_int h x x).const_mul _
  have he (z) : ‖observation X Y z x‖^2 ≤ v * inner ℝ (X z) x ^ 2 := by
    rw [observation, rankOne_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (g.bound z) (sq_nonneg _)
  have hint : Integrable (fun z => ‖observation X Y z x‖^2) μ := by
    refine hi.mono' (((h.outer_int g).apply_continuousLinearMap x).norm.aestronglyMeasurable.pow 2) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact he z
  refine ⟨hint, (integral_mono hint hi he).trans_eq ?_⟩
  rw [integral_const_mul,h.isotropic]

theorem White.variance (h : White μ X v) (g : White μ Y v) (x : E) :
    ∫ z, ‖deviation μ X Y z x‖^2 ∂μ ≤ v * ‖x‖^2 := by
  let m := cross μ X Y x
  obtain ⟨hi,hu⟩ := h.action_sq g x
  have hi' := (h.outer_int g).apply_continuousLinearMap x
  have he : (∫ z, inner ℝ m (observation X Y z x) ∂μ) = ‖m‖^2 := by
    rw [integral_inner hi', ← ContinuousLinearMap.integral_apply (h.outer_int g)]
    exact real_inner_self_eq_norm_sq m
  have ht : (fun z => ‖deviation μ X Y z x‖^2) =
      (fun z => ‖observation X Y z x‖^2 - 2 * inner ℝ m (observation X Y z x) + ‖m‖^2) := by
    funext z; rw [deviation, sub_apply, norm_sub_sq_real, real_inner_comm]
  have hi2 : Integrable (fun z => ‖observation X Y z x‖^2 -
      2 * inner ℝ m (observation X Y z x)) μ := hi.sub ((hi'.const_inner m).const_mul 2)
  rw [ht,integral_add hi2 (integrable_const _),
    integral_sub hi ((hi'.const_inner m).const_mul 2), integral_const_mul, he, integral_const,
    probReal_univ,one_smul]
  linarith [sq_nonneg ‖m‖]

theorem White.adjoint_variance (h : White μ X v) (g : White μ Y v) (y : F) :
    ∫ z, ‖ContinuousLinearMap.adjoint (deviation μ X Y z) y‖^2 ∂μ ≤ v * ‖y‖^2 := by
  have he (z) : ContinuousLinearMap.adjoint (deviation μ X Y z) = deviation μ Y X z := by
    simp only [deviation, map_sub, h.adjoint g, observation, adjoint_rankOne]
  simp_rw [he]
  exact g.variance h y

end AHT.Covariance
