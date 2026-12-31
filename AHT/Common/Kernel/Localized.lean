import AHT.Common.Kernel.Cover
import AHT.Common.Spline.Products
import AHT.Common.Support.Separated

/-! The concrete tensor contrasts are supported on disjoint rings and
have uniformly bounded squared amplitude times ring volume. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open Spline
variable {κ h : ℕ} (g : Detail κ h)

theorem located [NeZero d] (hu : 0 < u) {x : Point d}
    (hx : g.multi d (u*j) x ≠ 0) : x ∈ ringSet d u j := by
  have hh (a : Fin d) : (1:ℝ)/2 < 2^(u*j)*x a ∧ 2^(u*j)*x a < 1 := by
    apply g.support
    intro hz
    exact hx (Finset.prod_eq_zero (Finset.mem_univ a) hz)
  have hp : 0 < (2:ℝ)^(u*j) := by positivity
  refine ⟨⟨fun a => nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0:ℝ) ≤ 1/2)
    (hh a).1.le) hp,fun a => ?_⟩,?_⟩
  · change x a ≤ ((2:ℝ)^(u*j))⁻¹
    rw [← one_div,le_div_iff₀ hp,mul_comm]
    exact (hh a).2.le
  · intro he
    have ha := he.2 0
    change x 0 ≤ ((2:ℝ)^(u*(j+1)))⁻¹ at ha
    have hs : u*j+1 ≤ u*(j+1) := by rw [Nat.mul_add,mul_one]; omega
    have h₂ := ha.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs))
    rw [← one_div,le_div_iff₀ (by positivity),pow_succ] at h₂
    linarith [(hh 0).1]

theorem bounded : ∃ M : ℝ, 0 < M ∧ ∀ x, (g.f x)^2 ≤ M := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (g.f.continuous.pow 2).continuousOn
  refine ⟨|B|+1,by positivity,fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · have := (le_abs_self ((g.f x)^2)).trans (hB x hx)
    linarith [le_abs_self B]
  · rw [g.off hx]; simp; positivity

theorem magnitude (d u j : ℕ) {M : ℝ} (hm : ∀ x, (g.f x)^2 ≤ M) (x : Point d) :
    (g.multi d (u*j) x)^2 * (uniformCube d).real (ringSet d u j) ≤ M^d := by
  let a := (2:ℝ)^(u*j)
  have hp : 0 < a := by unfold a; positivity
  apply (mul_le_mul_of_nonneg_left (ring_volume d u j) (sq_nonneg _)).trans
  have he : (g.multi d (u*j) x)^2 ≤ (a*M)^d := by
    change (∏ i, g.dilate (u*j) (x i))^2 ≤ _
    rw [← Finset.prod_pow]
    have hl : (a*M)^d = ∏ _i : Fin d, a*M := by simp
    rw [hl]
    refine Finset.prod_le_prod (fun i _ => sq_nonneg _) fun i _ => ?_
    change (Real.sqrt a * g.f (a*x i))^2 ≤ _
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact mul_le_mul_of_nonneg_left (hm _) hp.le
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  change (a*M)^d*(a⁻¹)^d ≤ _
  rw [← mul_pow,mul_right_comm,mul_inv_cancel₀ hp.ne',one_mul]

end AHT.Common.Kernel
