import AHT.Examples.Separation
import AHT.Examples.SlutskyIBP

/-! # Weak Slutsky inequality and the separating functional -/

open MeasureTheory Real
noncomputable section
namespace AHT.Examples

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]

open Slutsky

/-- Distributional directional derivative. Integrability is required only
after multiplication by a compactly supported test function. -/
def Weak (μ : Measure V) (D : Set V) (u : V) (f g : V → ℝ) : Prop :=
  ∀ a : V → ℝ, ContDiff ℝ 1 a → HasCompactSupport a → tsupport a ⊆ D →
    Integrable (fun x => a x * g x) (μ.restrict D) ∧
    Integrable (fun x => derivative a u x * f x) (μ.restrict D) ∧
    (∫ x in D, a x * g x ∂μ) = - ∫ x in D, derivative a u x * f x ∂μ

namespace Slutsky

def functional (P : Measure V) (l : V →L[ℝ] ℝ) (u w : V) (v f : V → ℝ) :=
  -(∫ x, derivative (weight l * v) u x * f x ∂P) -
    ∫ x, derivative v w x * exp (f x) ∂P

variable {μ : Measure V} {D : Set V} {v φ a b : V → ℝ} {l : V →L[ℝ] ℝ} {u w : V}

theorem null (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ D)
    (hn : ∀ x, 0 ≤ v x) (ha : Weak μ D u φ a)
    (hb : Weak μ D w (fun x => exp (φ x)) (fun x => exp (φ x) * b x))
    (h : ∀ᵐ x ∂μ.restrict D, a x + exp (φ x - l x) * b x ≤ 0) :
    functional (μ.restrict D) l u w v φ ≤ 0 := by
  obtain ⟨h1,_,e1⟩ := ha (weight l * v) (l.contDiff.exp.mul hv) hc.mul_left
    (tsupport_mul_subset_right.trans hs)
  obtain ⟨h2,_,e2⟩ := hb v hv hc hs
  unfold functional
  rw [sub_eq_add_neg, ← e1, ← e2, ← integral_add h1 h2]
  apply integral_nonpos_of_ae
  filter_upwards [h] with x hx
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (exp_pos (l x)).le (hn x)) hx
  rw [mul_add, mul_mul_mul_comm, ← exp_add, add_sub_cancel] at hh
  simpa only [weight, Pi.mul_apply, Pi.zero_apply, mul_assoc, mul_comm, mul_left_comm] using hh

theorem exp_diff {x y K : ℝ} (hx : x ≤ K) :
    exp x - exp y ≤ exp K * |x-y| := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,add_sub_cancel] at he
  exact (show exp x - exp y ≤ exp x * (x-y) by linarith).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos x).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (abs_nonneg _)))

theorem exp_abs {x y K : ℝ} (hx : x ≤ K) (hy : y ≤ K) :
    |exp x - exp y| ≤ exp K * |x-y| := by
  rw [abs_sub_le_iff]
  exact ⟨exp_diff hx, by rw [abs_sub_comm x]; exact exp_diff hy⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Lipschitz bound for an integral pairing, on the original domain. -/
theorem pairing {P : Measure V} {A f g e : V → ℝ} {M C : ℝ}
    (hf : Integrable (fun x => A x * f x) P)
    (hg : Integrable (fun x => A x * g x) P)
    (he : Integrable e P)
    (hA : ∀ x, |A x| ≤ M) (h : ∀ᵐ x ∂P, |f x - g x| ≤ C * e x) :
    (∫ x, A x * f x ∂P) - (∫ x, A x * g x ∂P) ≤ M * C * ∫ x, e x ∂P := by
  rw [← integral_sub hf hg, ← integral_const_mul]
  refine integral_mono_ae (hf.sub hg) (he.const_mul _) ?_
  filter_upwards [h] with x hx
  rw [← mul_sub, mul_assoc]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (hA x) hx (abs_nonneg _) ((abs_nonneg _).trans (hA x))

variable [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure]

theorem perturbation (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ D) (hl : l u = -1) (w : V) {δ : ℝ} (hd : 0 < δ) :
    functional (μ.restrict D) l u w v (fun x => δ * v x) =
      δ / 2 * ∫ x in D, weight l x * v x ^ 2 ∂μ := by
  have h1 (x : V) (hx : x ∉ D) : derivative (weight l * v) u x * v x = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hs x) hx))
  have h2 (x : V) (hx : x ∉ D) : exp (δ * v x) * derivative v w x = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun h => hx (hs (tsupport_fderiv_apply_subset ℝ w h))))
  have h3 (x : V) (hx : x ∉ D) : weight l x * v x ^ 2 = 0 := by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
  unfold functional
  simp_rw [mul_left_comm _ δ, mul_comm (derivative v w _), integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    setIntegral_eq_integral_of_forall_compl_eq_zero h3,
    exp_integral μ hv hc w hd, weight_integral μ hv hc l u hl]
  ring

omit [FiniteDimensional ℝ V] in
theorem positive (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hn : (∫ x in D, v x ∂μ) = 1) (l : V →L[ℝ] ℝ) :
    0 < ∫ x in D, weight l x * v x ^ 2 ∂μ := by
  have hi : Integrable (fun x => weight l x * v x ^ 2) (μ.restrict D) := by
    simp_rw [sq]
    exact (l.continuous.rexp.mul (hv.continuous.mul hv.continuous)).integrable_of_hasCompactSupport
      hc.mul_left.mul_left
  have hp (x : V) : 0 ≤ weight l x * v x ^ 2 := mul_nonneg (exp_pos _).le (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hp) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg hp hi).mp h.symm
  have he : (∫ x in D, v x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx using sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hx).resolve_left (exp_pos _).ne')
  exact one_ne_zero (hn.symm.trans he)

theorem separation (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ D) (hn : ∀ x, 0 ≤ v x) (hnorm : (∫ x in D, v x ∂μ) = 1)
    (hl : l u = -1) (w : V) (K : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {φ h a b : V → ℝ} {δ : ℝ},
      Integrable φ (μ.restrict D) → (∀ᵐ x ∂μ.restrict D, φ x ≤ K) →
      Weak μ D u φ a →
      Weak μ D w (fun x => exp (φ x)) (fun x => exp (φ x) * b x) →
      (∀ᵐ x ∂μ.restrict D, a x + exp (φ x - l x) * b x ≤ 0) →
      (∀ᵐ x ∂μ.restrict D, h x = 0) → 0 < δ → δ ≤ 1 →
      c * δ ≤ distance (μ.restrict D) φ h v δ := by
  have ha : ContDiff ℝ 1 (weight l * v) := l.contDiff.exp.mul hv
  have hs' : tsupport (weight l * v) ⊆ D := tsupport_mul_subset_right.trans hs
  have hc' : HasCompactSupport (weight l * v) := hc.mul_left
  obtain ⟨A, hA⟩ := (hc'.fderiv_apply ℝ u).exists_bound_of_continuous (cont ha u)
  obtain ⟨B, hB⟩ := (hc.fderiv_apply ℝ w).exists_bound_of_continuous (cont hv w)
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hv.continuous
  let C := A + B * exp (max K L) + 1
  have hC : 0 < C := by
    have hA0 := (norm_nonneg _).trans (hA 0)
    have hB0 := (norm_nonneg _).trans (hB 0)
    unfold C
    positivity
  refine ⟨(∫ x in D, weight l x * v x ^ 2 ∂μ) / 2 / C,
    div_pos (half_pos (positive hv hc hnorm l)) hC, ?_⟩
  intro φ h a b δ hi hk h1 h2 h3 hz hd hd'
  have h0 := null hv hc hs hn h1 h2 h3
  have hp := perturbation (μ := μ) hv hc hs hl w hd
  have hv' : Integrable v (μ.restrict D) := hv.continuous.integrable_of_hasCompactSupport hc
  have he : Integrable (fun x => |φ x - δ * v x|) (μ.restrict D) :=
    (hi.sub (hv'.const_mul _)).abs
  have h4 := pairing (h1 _ ha hc' hs').2.1 (g := fun x => δ * v x)
    (((cont ha u).mul (continuous_const.mul hv.continuous)).integrable_of_hasCompactSupport
      ((hc'.fderiv_apply ℝ u).mul_right)) he
    (M := A) (fun x => by simpa only [derivative, norm_eq_abs] using hA x)
    (C := 1) (by simp)
  have h5 := pairing (h2 _ hv hc hs).2.1 (g := fun x => exp (δ * v x))
    (((cont hv w).mul (continuous_const.mul hv.continuous).rexp).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ w).mul_right)) he
    (M := B) (fun x => by simpa only [derivative, norm_eq_abs] using hB x)
    (C := exp (max K L)) (by
      filter_upwards [hk] with x hx
      exact exp_abs (hx.trans (le_max_left _ _))
        ((mul_le_of_le_one_left (hn x) hd').trans
          (((le_abs_self _).trans (by simpa only [norm_eq_abs] using hL x)).trans
            (le_max_right _ _))))
  rw [distance_zero hz, div_mul_eq_mul_div, div_le_iff₀ hC]
  unfold functional at hp h0
  unfold C
  have hp' : (0:ℝ) ≤ ∫ x in D, |φ x - δ * v x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  linarith only [h0, hp, h4, h5, hp']

end Slutsky
end AHT.Examples
