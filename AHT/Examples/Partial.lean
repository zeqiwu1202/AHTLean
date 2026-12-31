import AHT.Examples.Separation
import Mathlib.MeasureTheory.Integral.Prod

/-! # Partial linearity with different coordinate spaces -/

open MeasureTheory Real
noncomputable section
namespace AHT.Examples.Partial

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {u : X → ℝ} {v : Y → ℝ} {φ : X × Y → ℝ}

theorem orthogonal (hu : (∫ x, u x ∂μ) = 0) (hv : (∫ y, v y ∂ν) = 0)
    (z : X) (hi : Integrable (fun t => φ t * (u t.1 * v t.2)) (μ.prod ν))
    (hz : Integrable (fun t : X × Y => φ (z,t.2) * (u t.1 * v t.2)) (μ.prod ν))
    {g : X → ℝ} {b : Y → ℝ} (h : ∀ x y, φ (x,y) = g x + b y) :
    (∫ t, φ t * (u t.1 * v t.2) ∂μ.prod ν) = 0 := by
  have he : (∫ t : X × Y, φ (z,t.2) * (u t.1 * v t.2) ∂μ.prod ν) = 0 := by
    rw [integral_prod_symm _ hz]
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro y
    simp only [← mul_assoc,integral_mul_const,integral_const_mul,hu,mul_zero,zero_mul,
      Pi.zero_apply]
  have hf : (∫ t : X × Y, φ t * (u t.1 * v t.2) - φ (z,t.2) * (u t.1 * v t.2) ∂μ.prod ν)
      = 0 := by
    rw [integral_prod (fun t : X × Y => φ t * (u t.1 * v t.2) - φ (z,t.2) * (u t.1 * v t.2)) (hi.sub hz)]
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro x
    simp only [h, ← sub_mul,add_sub_add_right_eq_sub,integral_const_mul,hv,
      mul_zero,Pi.zero_apply]
  rwa [integral_sub hi hz,he,sub_zero] at hf

theorem tensor_norm (u : X → ℝ) (v : Y → ℝ) :
    (∫ t, |u t.1 * v t.2| ∂μ.prod ν) = (∫ x, |u x| ∂μ) * ∫ y, |v y| ∂ν := by
  simp_rw [abs_mul]
  exact integral_prod_mul (fun x => |u x|) (fun y => |v y|)

theorem separation (hu : (∫ x, u x ∂μ) = 0) (hv : (∫ y, v y ∂ν) = 0)
    (hui : Integrable u μ) (hvi : Integrable v ν)
    (hup : 0 < ∫ x, |u x| ∂μ) (hvp : 0 < ∫ y, |v y| ∂ν) {M : ℝ} (hm : 0 < M)
    (hb : ∀ᵐ t ∂μ.prod ν, |u t.1 * v t.2| ≤ M) :
    let ψ := fun t : X × Y => u t.1 * v t.2 / ∫ t, |u t.1 * v t.2| ∂μ.prod ν
    (∫ t, |ψ t| ∂μ.prod ν) = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ (φ : X × Y → ℝ) (z : X),
      Integrable φ (μ.prod ν) →
      Integrable (fun t : X × Y => φ (z,t.2) * (u t.1 * v t.2)) (μ.prod ν) →
      ∀ (g : X → ℝ) (b : Y → ℝ), (∀ x y, φ (x,y) = g x + b y) →
      ∀ δ : ℝ, c * δ ≤ distance (μ.prod ν) φ 0 ψ δ := by
  intro ψ
  let N := ∫ t, |u t.1 * v t.2| ∂μ.prod ν
  have hn : 0 < N := by unfold N; rw [tensor_norm]; exact mul_pos hup hvp
  have he : (∫ t, |ψ t| ∂μ.prod ν) = 1 :=
    normalized (v := fun t : X × Y => u t.1 * v t.2) hn
  have hi : Integrable ψ (μ.prod ν) := (hui.mul_prod hvi).div_const _
  have hb' : ∀ᵐ t ∂μ.prod ν, |ψ t| ≤ M/N := by
    filter_upwards [hb] with t ht
    change |u t.1 * v t.2 / N| ≤ _
    rw [abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right ht hn.le
  have hp := square_pos hi hb' (by rw [he]; norm_num)
  refine ⟨he,_,div_pos hp (div_pos hm hn),?_⟩
  intro φ z hφ hz g b h δ
  refine dual hφ hi (div_pos hm hn) hb' ?_ (Filter.Eventually.of_forall (fun _ => rfl)) δ
  have hi' : Integrable (fun t => φ t * (u t.1 * v t.2)) (μ.prod ν) := by
    have hh := hφ.bdd_mul (hui.mul_prod hvi).aestronglyMeasurable
      (show ∀ᵐ t ∂μ.prod ν, ‖u t.1 * v t.2‖ ≤ M by simpa only [norm_eq_abs] using hb)
    simpa only [mul_comm] using hh
  simp only [ψ,← mul_div_assoc,integral_div,orthogonal hu hv z hi' hz h,zero_div,le_refl]

end AHT.Examples.Partial
