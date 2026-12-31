import AHT.LowerBound.Design
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The four branches of the threshold function and the bounds used to build the CDF. -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace AHT.LowerBound.Response

def cap (t M y : ℝ) : ℝ := min |y-t| M

def excess (t M y : ℝ) : ℝ := max (|y-t| - M) 0

def perturbed (h t M a b y : ℝ) : ℝ := y-h + a * cap t M y + b * excess t M y

def clipped (h K y : ℝ) : ℝ := min (max (y-h) 0) K

theorem coeff_bound {J B ν u v : ℝ} (hJ : 0 < J)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1/4) (hu : |u| ≤ B * √J) (hv : |v| ≤ B) :
    |Design.c₀ B * ν / √J * u| + |Design.c₀ B * v| ≤ 5/32 := by
  have hc := Design.c₀_pos B
  rw [abs_mul, abs_mul (Design.c₀ B), abs_of_pos hc, abs_of_nonneg
    (by positivity : 0 ≤ Design.c₀ B * ν / √J)]
  have h := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ Design.c₀ B * ν / √J)
  rw [show Design.c₀ B * ν / √J * (B * √J) = Design.c₀ B * B * ν by field_simp] at h
  have h' := mul_le_mul_of_nonneg_right (Design.c₀_bound B) hν
  linarith [mul_le_mul_of_nonneg_left hv hc.le, Design.c₀_bound B]

private theorem min_lip (x y K : ℝ) : |min x K - min y K| ≤ |x-y| := by
  rw [abs_le]
  have h := le_abs_self (x-y)
  have h' := neg_le_abs (x-y)
  rcases le_total x K with hx | hx <;> rcases le_total y K with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]; constructor <;> linarith
  · rw [min_eq_left hx, min_eq_right hy]; constructor <;> linarith
  · rw [min_eq_right hx, min_eq_left hy]; constructor <;> linarith
  · rw [min_eq_right hx, min_eq_right hy]; constructor <;> linarith

theorem cap_lip (t M x y : ℝ) : |cap t M x - cap t M y| ≤ |x-y| := by
  refine (min_lip _ _ _).trans ?_
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-t) (y-t)

theorem excess_lip (t M x y : ℝ) : |excess t M x - excess t M y| ≤ |x-y| := by
  have hneg (r : ℝ) : min (-r) 0 = -max r 0 := by
    rcases le_total r 0 with h | h
    · rw [max_eq_right h, min_eq_right (neg_nonneg.mpr h), neg_zero]
    rw [max_eq_left h, min_eq_left (neg_nonpos.mpr h)]
  have h := min_lip (-(|y-t|-M)) (-(|x-t|-M)) 0
  rw [hneg, hneg, neg_sub_neg, neg_sub_neg, sub_sub_sub_cancel_right] at h
  exact h.trans (by simpa only [sub_sub_sub_cancel_right] using
    abs_abs_sub_abs_le_abs_sub (x-t) (y-t))

private theorem perturb_abs {a b D u v : ℝ} (hab : |a| + |b| ≤ 1/4)
    (hu : |u| ≤ D) (hv : |v| ≤ D) : |a*u + b*v| ≤ D/4 := by
  have hd := (abs_nonneg u).trans hu
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg a),
    mul_le_mul_of_nonneg_left hv (abs_nonneg b), mul_le_mul_of_nonneg_right hab hd]

theorem perturbed_slopes {h t M a b x y : ℝ} (hab : |a| + |b| ≤ 1/4) (hxy : x ≤ y) :
    (3/4)*(y-x) ≤ perturbed h t M a b y - perturbed h t M a b x ∧
    perturbed h t M a b y - perturbed h t M a b x ≤ (5/4)*(y-x) := by
  have hp := perturb_abs hab (cap_lip t M y x) (excess_lip t M y x)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le] at hp
  unfold perturbed
  constructor <;> linarith [hp.1, hp.2]

theorem perturbed_size {h t M a b y B V : ℝ} (hab : |a| + |b| ≤ 1/4) (hM : 0 ≤ M)
    (hy : |y-h| ≤ 2*B) (ht : |t-h| ≤ V) :
    |perturbed h t M a b y - (y-h)| ≤ (2*B+V)/4 := by
  have he := (abs_sub_le y h t)
  rw [abs_sub_comm h t] at he
  have hu : |cap t M y| ≤ 2*B+V := by
    rw [cap, abs_of_nonneg (le_min (abs_nonneg _) hM)]
    exact (min_le_left _ _).trans (he.trans (add_le_add hy ht))
  have hv : |excess t M y| ≤ 2*B+V := by
    rw [excess, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith [abs_nonneg (y-t)])
  rw [perturbed, add_assoc, add_sub_cancel_left]
  exact perturb_abs hab hu hv

/-- All branches have slopes in [0,3/2]. -/
def Regular (H : ℝ → ℝ) : Prop := ∀ x y : ℝ, x ≤ y →
  0 ≤ H y - H x ∧ H y - H x ≤ (3/2)*(y-x)

theorem regular_perturbed (h t M a b : ℝ) (hab : |a| + |b| ≤ 1/4) :
    Regular (perturbed h t M a b) := by
  intro x y hxy
  obtain ⟨hl, hu⟩ := perturbed_slopes (h := h) (t := t) (M := M) hab hxy
  constructor <;> linarith

theorem clipped_slopes (h K x y : ℝ) (hxy : x ≤ y) :
    0 ≤ clipped h K y - clipped h K x ∧ clipped h K y - clipped h K x ≤ y-x := by
  have h₁ := max_le_max_left (0:ℝ) (sub_le_sub_right hxy h)
  rw [max_comm 0, max_comm 0] at h₁
  have h₂ := min_le_min_right K h₁
  have h₃ := min_lip (max (y-h) 0) (max (x-h) 0) K
  rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)] at h₃
  refine ⟨sub_nonneg.mpr h₂, h₃.trans ?_⟩
  rcases le_total 0 (y-h) with hy | hy
  · rw [max_eq_left hy]
    linarith [le_max_left (x-h) 0]
  rw [max_eq_right hy]
  linarith [le_max_right (x-h) 0]

theorem clipped_derivative (h K x : ℝ) :
    0 ≤ deriv (clipped h K) x ∧ deriv (clipped h K) x ≤ 1 := by
  have hm : Monotone (clipped h K) := fun _ _ hxy => sub_nonneg.mp (clipped_slopes h K _ _ hxy).1
  have hl : LipschitzWith 1 (clipped h K) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total z y with hzy | hyz
    · rw [abs_of_nonneg (clipped_slopes h K _ _ hzy).1, abs_of_nonneg (sub_nonneg.mpr hzy)]
      exact (clipped_slopes h K _ _ hzy).2
    rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (clipped_slopes h K _ _ hyz).1,
      abs_of_nonneg (sub_nonneg.mpr hyz)]
    exact (clipped_slopes h K _ _ hyz).2
  refine ⟨hm.deriv_nonneg, (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz hl

theorem regular_clipped (h K : ℝ) : Regular (clipped h K) := by
  intro x y hxy
  obtain ⟨hl,hu⟩ := clipped_slopes h K x y hxy
  exact ⟨hl, hu.trans (by linarith)⟩

theorem regular_linear (h : ℝ) : Regular (fun y => y-h) := by
  intro x y hxy
  constructor <;> linarith

theorem regular_zero : Regular (fun _ => 0) := by
  intro x y hxy
  constructor <;> linarith

namespace Regular

variable {H : ℝ → ℝ}

theorem monotone (h : Regular H) : Monotone H := fun _ _ hxy => sub_nonneg.mp (h _ _ hxy).1

theorem lipschitz (h : Regular H) : LipschitzWith (⟨3/2, by norm_num⟩ : ℝ≥0) H := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have he (a b : ℝ) (hab : a ≤ b) : dist (H b) (H a) ≤ (3/2) * dist b a := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (h _ _ hab).1,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (h _ _ hab).2
  rcases le_total y x with h | h
  · exact he y x h
  rw [dist_comm, dist_comm x y]
  exact he x y h

theorem ac (h : Regular H) (a b : ℝ) : AbsolutelyContinuousOnInterval H a b :=
  h.lipschitz.lipschitzOnWith.absolutelyContinuousOnInterval

theorem derivative (h : Regular H) (x : ℝ) : 0 ≤ deriv H x ∧ deriv H x ≤ 3/2 := by
  refine ⟨h.monotone.deriv_nonneg, (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz h.lipschitz

theorem integral (h : Regular H) {x y : ℝ} (hxy : x ≤ y) :
    ∫ z in Set.Icc x y, deriv H z = H y - H x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy]
  exact (h.ac x y).integral_deriv_eq_sub

end Regular
end AHT.LowerBound.Response
