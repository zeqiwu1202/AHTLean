import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Group.Integral

/-! Smooth compactly supported profiles used in the lower bounds. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound.Bump

abbrev Point (d : ℕ) := Fin d → ℝ

def beta (t : ℝ) : ℝ :=
  if 1/4 < t ∧ t < 3/4 then Real.exp (16 - ((t-1/4)*(3/4-t))⁻¹) else 0

theorem beta_inside {t : ℝ} (ht : t ∈ Set.Ioo (1/4 : ℝ) (3/4)) :
    beta t = Real.exp (16 - ((t-1/4)*(3/4-t))⁻¹) := by
  exact if_pos ht

theorem beta_outside {t : ℝ} (ht : t ∉ Set.Ioo (1/4 : ℝ) (3/4)) :
    beta t = 0 := by
  exact if_neg ht

theorem beta_eq_glue (t : ℝ) :
    beta t = Real.exp 16 * expNegInvGlue ((t-1/4)*(3/4-t)) := by
  by_cases ht : t ∈ Set.Ioo (1/4 : ℝ) (3/4)
  · have hp := mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    rw [beta_inside ht,expNegInvGlue,if_neg hp.not_ge,←Real.exp_add,sub_eq_add_neg]
  have hn : (t - 1/4)*(3/4 - t) ≤ 0 := by
    by_cases h : 1/4 < t
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
        (sub_nonpos.mpr (le_of_not_gt fun hh => ht ⟨h, hh⟩))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h))
        (sub_nonneg.mpr (by linarith))
  rw [beta_outside ht, expNegInvGlue.zero_of_nonpos hn, mul_zero]

theorem beta_nonneg (t : ℝ) : 0 ≤ beta t := by
  rw [beta_eq_glue]
  exact mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)

theorem beta_center : beta (1/2) = 1 := by
  rw [beta_inside (by norm_num : (1/2 : ℝ) ∈ Set.Ioo (1/4 : ℝ) (3/4))]
  norm_num

theorem beta_le_one (t : ℝ) : beta t ≤ 1 := by
  rw [← beta_center, beta_eq_glue, beta_eq_glue]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply expNegInvGlue.monotone
  nlinarith [sq_nonneg (t - 1/2)]

theorem beta_symmetric (t : ℝ) : beta (1-t) = beta t := by
  rw [beta_eq_glue,beta_eq_glue]
  rw [show (1-t-1/4)*(3/4-(1-t)) = (t-1/4)*(3/4-t) by ring]

theorem beta_smooth : ContDiff ℝ ∞ beta := by
  rw [show beta = _ from funext beta_eq_glue]
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)))

theorem beta_compact : HasCompactSupport beta := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1/4 : ℝ)) (b := 3/4))
  intro t ht
  exact beta_outside (mt (fun h => Set.Ioo_subset_Icc_self h) ht)

variable {d : ℕ}

def profile (x : Point d) : ℝ := ∏ i, beta (x i)

theorem profile_nonneg (x : Point d) : 0 ≤ profile x :=
  prod_nonneg fun i _ => beta_nonneg (x i)

theorem profile_le_one (x : Point d) : profile x ≤ 1 :=
  prod_le_one (fun i _ => beta_nonneg (x i)) (fun i _ => beta_le_one (x i))

theorem profile_symmetric (x : Point d) : profile (1-x) = profile x := by
  simp [profile, beta_symmetric]

theorem profile_center : profile (fun _ : Fin d => 1/2) = 1 := by
  simp only [profile, beta_center, prod_const_one]

theorem profile_smooth : ContDiff ℝ ∞ (profile (d := d)) :=
  contDiff_prod (f := fun (i : Fin d) (x : Point d) => beta (x i))
    fun i _ => beta_smooth.comp (contDiff_apply ℝ ℝ i)

theorem profile_mem {x : Point d} (hx : profile x ≠ 0) (i : Fin d) :
    x i ∈ Set.Ioo (1/4 : ℝ) (3/4) := by
  by_contra h
  exact hx (prod_eq_zero (mem_univ i) (beta_outside h))

theorem profile_compact : HasCompactSupport (profile (d := d)) := by
  apply HasCompactSupport.intro
    (isCompact_Icc (a := fun _ : Fin d => (1/4 : ℝ)) (b := fun _ => (3/4 : ℝ)))
  intro x hx
  by_contra h
  exact hx ⟨fun i => (profile_mem h i).1.le, fun i => (profile_mem h i).2.le⟩

def mass (d : ℕ) : ℝ := ∫ x : Point d, profile x

theorem mass_pos (d : ℕ) : 0 < mass d :=
  profile_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    profile_compact profile_nonneg (by rw [profile_center]; norm_num :
      profile (fun _ : Fin d => 1/2) ≠ 0)

def variance (i : Fin d) : ℝ := ∫ x : Point d, (x i - 1/2)^2 * profile x ^ 2

theorem variance_pos (i : Fin d) : 0 < variance i := by
  have hc : Continuous (fun x : Point d => (x i - 1/2)^2 * profile x ^ 2) :=
    (((continuous_apply i).sub continuous_const).pow 2).mul (profile_smooth.continuous.pow 2)
  have hk : HasCompactSupport (fun x : Point d => (x i - 1/2)^2 * profile x ^ 2) := by
    simp only [pow_two]
    exact HasCompactSupport.mul_left (HasCompactSupport.mul_left profile_compact)
  have hp : 0 < profile (fun _ : Fin d => 3/8) := by
    apply prod_pos
    intro j _
    rw [beta_inside (by norm_num : (3/8 : ℝ) ∈ Set.Ioo (1/4 : ℝ) (3/4))]
    exact Real.exp_pos _
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := fun _ => 3/8) hk (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne')

/-- The normalized odd profile. Set i to the first coordinate for the paper. -/
def odd (i : Fin d) (x : Point d) : ℝ := (x i - 1/2) * profile x / √(variance i)

theorem odd_smooth (i : Fin d) : ContDiff ℝ ∞ (odd i) := by
  unfold odd
  simp only [div_eq_mul_inv]
  exact (((contDiff_apply ℝ ℝ i).sub contDiff_const).mul profile_smooth).mul contDiff_const

theorem odd_compact (i : Fin d) : HasCompactSupport (odd i) := by
  unfold odd
  simp only [div_eq_mul_inv]
  exact HasCompactSupport.mul_right (HasCompactSupport.mul_left profile_compact)

theorem odd_reflect (i : Fin d) (x : Point d) : odd i (1-x) = - odd i x := by
  rw [odd, profile_symmetric, Pi.sub_apply, Pi.one_apply, odd]
  ring

theorem integral_zero_of_reflection (f : Point d → ℝ) (ho : ∀ x, f (1-x) = -f x) :
    ∫ x, f x = 0 := by
  have h := Measure.integral_comp_smul volume (fun x => f (1+x)) (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg, ho, integral_neg,
    abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul, integral_add_left_eq_self] at h
  linarith

theorem odd_mean (i : Fin d) : ∫ x, odd i x = 0 :=
  integral_zero_of_reflection (odd i) (odd_reflect i)

theorem profile_odd_inner (i : Fin d) : ∫ x, profile x * odd i x = 0 := by
  apply integral_zero_of_reflection
  intro x
  rw [odd_reflect, profile_symmetric, mul_neg]

theorem odd_norm (i : Fin d) : ∫ x, odd i x ^ 2 = 1 := by
  simp only [odd, div_pow, mul_pow, Real.sq_sqrt (variance_pos i).le, integral_div]
  exact div_self (variance_pos i).ne'

theorem abs_odd_bound (i : Fin d) (x : Point d) :
    |odd i x| ≤ 1 / (4 * √(variance i)) * profile x := by
  by_cases hx : profile x = 0
  · simp [odd, hx]
  have hs := Real.sqrt_pos.mpr (variance_pos i)
  have hm := profile_mem hx i
  have hb : |x i - 1/2| ≤ 1/4 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [odd, abs_div, abs_mul, abs_of_nonneg (profile_nonneg x), abs_of_pos hs,
    show 1 / (4 * √(variance i)) * profile x = ((1/4) * profile x) / √(variance i) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (profile_nonneg x)) hs.le

end AHT.LowerBound.Bump
