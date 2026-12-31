import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import AHT.Examples.Shape
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Flat smooth baseline shared by the five shape examples -/

open Real
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Shape
open Slutsky

def χ (t : ℝ) := ∫ u in (0:ℝ)..t, (t-u) * expNegInvGlue u
def χ₁ (t : ℝ) := ∫ u in (0:ℝ)..t, expNegInvGlue u
def χ₂ := expNegInvGlue

private theorem primitive {f : ℝ → ℝ} (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => ∫ u in (0:ℝ)..x, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem second_deriv (t : ℝ) : HasDerivAt χ₁ (χ₂ t) t :=
  primitive (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous t

theorem first_deriv (t : ℝ) : HasDerivAt χ (χ₁ t) t := by
  have hc : Continuous expNegInvGlue := (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous
  have hd : Continuous (fun x => x * expNegInvGlue x) := continuous_id.mul hc
  have he : χ = fun x => x * χ₁ x - ∫ u in (0:ℝ)..x, u * expNegInvGlue u := by
    funext x
    unfold χ χ₁
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub ((show Continuous (fun u => x * expNegInvGlue u) from continuous_const.mul hc).intervalIntegrable _ _)
      (hd.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  rw [he]
  convert ((hasDerivAt_id' t).mul (second_deriv t)).sub (primitive hd t) using 1
  simp [χ₂]

theorem smooth : ContDiff ℝ ∞ χ := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (first_deriv t).differentiableAt,?_⟩
  rw [show deriv χ = χ₁ from funext fun t => (first_deriv t).deriv]
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (second_deriv t).differentiableAt,?_⟩
  rw [show deriv χ₁ = χ₂ from funext fun t => (second_deriv t).deriv]
  exact expNegInvGlue.contDiff

theorem positive {x : ℝ} (hx : 0 < x) : 0 < χ x ∧ 0 < χ₁ x ∧ 0 < χ₂ x := by
  have hc : Continuous expNegInvGlue := (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous
  refine ⟨?_,?_,expNegInvGlue.pos_of_pos hx⟩
  · apply intervalIntegral.integral_pos hx ((continuous_const.sub continuous_id).mul hc).continuousOn
    · exact fun t ht => mul_nonneg (sub_nonneg.mpr ht.2) (expNegInvGlue.pos_of_pos ht.1).le
    exact ⟨x/2,⟨by linarith,by linarith⟩,mul_pos (by change 0 < x-x/2; linarith) (expNegInvGlue.pos_of_pos (by linarith))⟩
  · exact intervalIntegral.integral_pos hx hc.continuousOn
      (fun t ht => (expNegInvGlue.pos_of_pos ht.1).le) ⟨x,⟨hx.le,le_rfl⟩,expNegInvGlue.pos_of_pos hx⟩

theorem vanish {x : ℝ} (hx : x ≤ 0) : χ x = 0 ∧ χ₁ x = 0 ∧ χ₂ x = 0 := by
  have hg (t) (ht : t ∈ Set.uIcc 0 x) : expNegInvGlue t = 0 := by
    rw [Set.uIcc_of_ge hx] at ht
    exact expNegInvGlue.zero_of_nonpos ht.2
  refine ⟨?_,?_,expNegInvGlue.zero_of_nonpos hx⟩
  · unfold χ
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
      (fun t ht => by rw [hg t ht,mul_zero])]
    simp
  · unfold χ₁
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) hg]
    simp

theorem nonneg (x : ℝ) : 0 ≤ χ x ∧ 0 ≤ χ₁ x ∧ 0 ≤ χ₂ x := by
  rcases le_or_gt x 0 with hx|hx
  · obtain ⟨h,h1,h2⟩ := vanish hx
    exact ⟨h.ge,h1.ge,h2.ge⟩
  obtain ⟨h,h1,h2⟩ := positive hx
  exact ⟨h.le,h1.le,h2.le⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : V →L[ℝ] ℝ} {c η : ℝ} {u w : V}

def baseline (l : V →L[ℝ] ℝ) (c η : ℝ) (x : V) := η * χ (l x - c)

theorem baseline_smooth : ContDiff ℝ ∞ (baseline l c η) :=
  contDiff_const.mul (smooth.comp (l.contDiff.sub contDiff_const))

theorem baseline_zero {x : V} (hx : l x ≤ c) : baseline l c η x = 0 := by
  rw [baseline, (vanish (sub_nonpos.mpr hx)).1,mul_zero]

theorem first (hu : l u = 1) : derivative (baseline l c η) u =
    fun x => η * χ₁ (l x - c) := by
  funext x
  have h := (((first_deriv (l x - c)).comp_hasFDerivAt x
    (l.hasFDerivAt.sub_const c)).const_mul η).fderiv
  unfold derivative
  rw [show fderiv ℝ (baseline l c η) x = _ from h]
  simp only [ContinuousLinearMap.smul_apply, hu, smul_eq_mul,mul_one]

theorem second_formula (hu : l u = 1) (hw : l w = 1) :
    derivative (derivative (baseline l c η) w) u = fun x => η * χ₂ (l x - c) := by
  rw [first hw]
  funext x
  have h := (((second_deriv (l x - c)).comp_hasFDerivAt x
    (l.hasFDerivAt.sub_const c)).const_mul η).fderiv
  unfold derivative
  rw [show fderiv ℝ (fun y => η * χ₁ (l y - c)) x = _ from h]
  simp only [ContinuousLinearMap.smul_apply, hu, smul_eq_mul,mul_one]

theorem margin {U : Set V} (hc : IsCompact U) (hne : U.Nonempty)
    (hU : ∀ x ∈ U, c < l x) (hη : η ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ U,
      r ≤ |η| * χ₁ (l x - c) ∧ r ≤ |η| * χ₂ (l x - c) := by
  have h1 : Continuous χ₁ := continuous_iff_continuousAt.mpr
    fun x => (second_deriv x).continuousAt
  have h2 : Continuous χ₂ :=
    (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).continuous
  let f := fun x : V => min (|η| * χ₁ (l x - c)) (|η| * χ₂ (l x - c))
  have hf : Continuous f := (continuous_const.mul
    (h1.comp (l.continuous.sub continuous_const))).min
    (continuous_const.mul (h2.comp (l.continuous.sub continuous_const)))
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hne hf.continuousOn
  obtain ⟨_,hp,hq⟩ := positive (sub_pos.mpr (hU x hx))
  refine ⟨f x, lt_min (mul_pos (abs_pos.mpr hη) hp) (mul_pos (abs_pos.mpr hη) hq),
    fun y hy => ?_⟩
  exact le_min_iff.mp (hm hy)

end AHT.Examples.Shape
