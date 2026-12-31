import AHT.Examples.Slutsky

/-! # Test functions for the four linear shape restrictions -/

open MeasureTheory Real
noncomputable section
namespace AHT.Examples.Shape
open Slutsky

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ψ φ a b : V → ℝ} {u w : V}

theorem diff_one (hψ : ContDiff ℝ 2 ψ) (u : V) :
    ContDiff ℝ 1 (derivative ψ u) :=
  (hψ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

variable [MeasurableSpace V] {μ : Measure V} {D : Set V}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem nonnegative (hp : ∀ x, 0 ≤ ψ x) (h : ∀ᵐ x ∂μ.restrict D, 0 ≤ φ x) :
    (∫ x in D, φ x * -ψ x ∂μ) ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [h] with x hx using mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr (hp x))

theorem monotone (hp : ∀ x, 0 ≤ ψ x) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ D) (hd : Weak μ D u φ a) (h : ∀ᵐ x ∂μ.restrict D, 0 ≤ a x) :
    (∫ x in D, φ x * derivative ψ u x ∂μ) ≤ 0 := by
  have he := (hd ψ hψ hc hs).2.2
  simp_rw [mul_comm (φ _)]
  apply nonpos_of_neg_nonneg
  rw [← he]
  apply integral_nonneg_of_ae
  filter_upwards [h] with x hx using mul_nonneg (hp x) hx

/-- Take u = w for convexity and distinct coordinate vectors for supermodularity. -/
theorem second (hp : ∀ x, 0 ≤ ψ x) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ D) (h1 : Weak μ D u φ a) (h2 : Weak μ D w a b)
    (h : ∀ᵐ x ∂μ.restrict D, 0 ≤ b x) :
    (∫ x in D, φ x * -derivative (derivative ψ w) u x ∂μ) ≤ 0 := by
  have he := (h1 _ (diff_one hψ w) (hc.fderiv_apply ℝ w)
    ((tsupport_fderiv_apply_subset ℝ w).trans hs)).2.2
  simp_rw [mul_neg, integral_neg, mul_comm (φ _)]
  rw [← he]
  simp_rw [mul_comm _ (a _)]
  exact monotone hp (hψ.of_le (by norm_num)) hc hs h2 h

variable [BorelSpace V] [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ V] in
theorem certificate (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ D) (hx : ∃ x, ψ x ≠ 0) :
    let v := fun x => ψ x / ∫ y in D, |ψ y| ∂μ
    (∫ x in D, |v x| ∂μ) = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ {φ h : V → ℝ}, Integrable φ (μ.restrict D) →
        (∫ x in D, φ x * ψ x ∂μ) ≤ 0 → (∀ᵐ x ∂μ.restrict D, h x = 0) →
        ∀ δ : ℝ, c * δ ≤ distance (μ.restrict D) φ h v δ := by
  obtain ⟨x,hx⟩ := hx
  have hn : 0 < ∫ x in D, |ψ x| ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy)])]
    exact hψ.abs.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hc.comp_left (g := (|·|)) (by simp)) (fun y => abs_nonneg _) (abs_ne_zero.mpr hx)
  intro v
  have hn' : (∫ x in D, |v x| ∂μ) = 1 := normalized hn
  have hv : Continuous v := hψ.div_const _
  have hv' : HasCompactSupport v := hc.comp_left (g := fun t => t / ∫ y in D, |ψ y| ∂μ) (by simp)
  obtain ⟨M,hM⟩ := hv'.exists_bound_of_continuous hv
  have hM' : 0 < M + 1 := by linarith [(norm_nonneg _).trans (hM x)]
  have hb : ∀ᵐ y ∂μ.restrict D, |v y| ≤ M + 1 :=
    Filter.Eventually.of_forall fun y => by rw [← norm_eq_abs]; linarith [hM y]
  have hi : Integrable v (μ.restrict D) := hv.integrable_of_hasCompactSupport hv'
  refine ⟨hn', _, div_pos (square_pos hi hb (by rw [hn']; norm_num)) hM', ?_⟩
  intro φ h hφ hsep hz δ
  apply dual hφ hi hM' hb _ hz
  simp only [v, ← mul_div_assoc, integral_div]
  exact div_nonpos_of_nonpos_of_nonneg hsep hn.le

variable [FiniteDimensional ℝ V]

/-- A nonzero weighted moment remains nonzero after differentiation in a
direction on which the exponent has slope 1. -/
theorem derivative_moment (μ : Measure V) [μ.IsAddHaarMeasure] (l : V →L[ℝ] ℝ)
    (hu : l u = 1) (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ) :
    (∫ x, weight l x * derivative ψ u x ∂μ) = -∫ x, weight l x * ψ x ∂μ := by
  have he (x : V) : derivative (weight l) u x = weight l x := by
    unfold derivative weight
    rw [l.hasFDerivAt.exp.fderiv, ContinuousLinearMap.smul_apply, hu, smul_eq_mul,mul_one]
  rw [compact_ibp μ u (a := weight l) l.contDiff.exp hψ hc]
  simp_rw [he]

theorem derivatives_nonzero (μ : Measure V) [μ.IsAddHaarMeasure] (l : V →L[ℝ] ℝ)
    (hu : l u = 1) (hw : l w = 1) (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ 2 ψ)
    (hn : ∀ x, 0 ≤ ψ x) (hx : ∃ x, ψ x ≠ 0) :
    (∃ x, derivative ψ w x ≠ 0) ∧ (∃ x, -derivative (derivative ψ w) u x ≠ 0) := by
  obtain ⟨x,hx⟩ := hx
  have hp : 0 < ∫ y, weight l y * ψ y ∂μ :=
    (l.continuous.rexp.mul hψ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hc.mul_left (fun y => mul_nonneg (exp_pos _).le (hn y)) (mul_ne_zero (exp_pos _).ne' hx)
  have h1 := derivative_moment μ l hw hc (hψ.of_le (by norm_num))
  have h2 := derivative_moment (ψ := derivative ψ w) μ l hu (hc.fderiv_apply ℝ w) (diff_one hψ w)
  rw [h1] at h2
  constructor
  · by_contra! hz
    simp_rw [hz, mul_zero, integral_zero] at h1
    linarith
  · by_contra! hz
    simp only [neg_eq_zero] at hz
    simp_rw [hz, mul_zero, integral_zero] at h2
    linarith

end AHT.Examples.Shape
