import AHT.Examples.Baseline

/-! # Stability of the shape constraints under localized perturbations -/

open Real
noncomputable section
namespace AHT.Examples.Shape
open Slutsky

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : V →L[ℝ] ℝ} {c η r : ℝ} {u w : V} {g : V → ℝ} {U : Set V}

theorem add (f g : V → ℝ) (u : V) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    derivative (f + g) u = derivative f u + derivative g u := by
  funext x
  unfold derivative
  rw [fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  rfl

theorem continuous_two : ContDiff ℝ 2 (baseline l c η) := by
  exact baseline_smooth.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))

omit [NormedSpace ℝ V] in
theorem perturb_bound {f : V → ℝ} (hn : ∀ x, 0 ≤ f x) (h : ∀ x ∈ U, r ≤ |η| * f x)
    (hg : ∀ x, |g x| ≤ r) (hs : tsupport g ⊆ U) (x : V) :
    |g x| ≤ |η| * f x := by
  by_cases hx : x ∈ U
  · exact (hg x).trans (h x hx)
  rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), abs_zero]
  exact mul_nonneg (abs_nonneg _) (hn x)

theorem pos_first (hu : l u = 1) (hp : 0 < η)
    (h : ∀ x ∈ U, r ≤ |η| * χ₁ (l x - c)) (hg : ContDiff ℝ 1 g)
    (hb : ∀ x, |derivative g u x| ≤ r) (hs : tsupport g ⊆ U) (x : V) :
    0 ≤ derivative (baseline l c η + g) u x := by
  have hi := perturb_bound (fun y => (nonneg (l y - c)).2.1) h hb
    ((tsupport_fderiv_apply_subset ℝ u).trans hs) x
  rw [abs_of_pos hp,abs_le] at hi
  rw [add _ _ _ (continuous_two.of_le (by norm_num)) hg, first hu, Pi.add_apply]
  exact neg_le_iff_add_nonneg'.mp hi.1

theorem neg_first (hu : l u = 1) (hp : η < 0)
    (h : ∀ x ∈ U, r ≤ |η| * χ₁ (l x - c)) (hg : ContDiff ℝ 1 g)
    (hb : ∀ x, |derivative g u x| ≤ r) (hs : tsupport g ⊆ U) (x : V) :
    derivative (baseline l c η + g) u x ≤ 0 := by
  have hi := perturb_bound (fun y => (nonneg (l y - c)).2.1) h hb
    ((tsupport_fderiv_apply_subset ℝ u).trans hs) x
  rw [abs_of_neg hp,neg_mul,abs_le] at hi
  rw [add _ _ _ (continuous_two.of_le (by norm_num)) hg, first hu, Pi.add_apply]
  linarith [hi.2]

theorem slutsky (hu : l u = 1) (hw : l w = 1) (hp : η < 0)
    (h : ∀ x ∈ U, r ≤ |η| * χ₁ (l x - c)) (hg : ContDiff ℝ 1 g)
    (hb : ∀ x, |derivative g u x| ≤ r) (hd : ∀ x, |derivative g w x| ≤ r)
    (hs : tsupport g ⊆ U) (x : V) (z : ℝ) :
    derivative (baseline l c η + g) u x + exp z * derivative (baseline l c η + g) w x ≤ 0 :=
  add_nonpos (neg_first hu hp h hg hb hs x)
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (neg_first hw hp h hg hd hs x))

theorem pos_second (hu : l u = 1) (hw : l w = 1) (hp : 0 < η)
    (h : ∀ x ∈ U, r ≤ |η| * χ₂ (l x - c)) (hg : ContDiff ℝ 2 g)
    (hb : ∀ x, |derivative (derivative g w) u x| ≤ r) (hs : tsupport g ⊆ U) (x : V) :
    0 ≤ derivative (derivative (baseline l c η + g) w) u x := by
  have hi := perturb_bound (fun y => (nonneg (l y - c)).2.2) h hb
    ((tsupport_fderiv_apply_subset ℝ u).trans ((tsupport_fderiv_apply_subset ℝ w).trans hs)) x
  rw [abs_of_pos hp,abs_le] at hi
  rw [add _ _ _ (continuous_two.of_le (by norm_num)) (hg.of_le (by norm_num)),
    add _ _ _ (diff_one continuous_two w) (diff_one hg w),second_formula hu hw,Pi.add_apply]
  exact neg_le_iff_add_nonneg'.mp hi.1

theorem pos_value (hp : 0 < η) (hg : ∀ x, 0 ≤ g x) (x : V) :
    0 ≤ (baseline l c η + g) x := add_nonneg (mul_nonneg hp.le (nonneg _).1) (hg x)

end AHT.Examples.Shape
