import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Dual certificates for the L¹ separation condition -/

open MeasureTheory Filter
noncomputable section
namespace AHT.Examples

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ v h : X → ℝ} {M δ : ℝ}

def distance (μ : Measure X) (φ h v : X → ℝ) (δ : ℝ) :=
  ∫ x, |φ x - h x - δ * v x| ∂μ

theorem distance_zero (hz : ∀ᵐ x ∂μ, h x = 0) (φ v : X → ℝ) (δ : ℝ) :
    distance μ φ h v δ = ∫ x, |φ x - δ * v x| ∂μ := by
  apply integral_congr_ae
  filter_upwards [hz] with x hx using by rw [hx, sub_zero]

theorem dual (hφ : Integrable φ μ) (hv : Integrable v μ)
    (hm : 0 < M) (hb : ∀ᵐ x ∂μ, |v x| ≤ M)
    (hsep : (∫ x, φ x * v x ∂μ) ≤ 0)
    (hz : ∀ᵐ x ∂μ, h x = 0) (δ : ℝ) :
    ((∫ x, v x ^ 2 ∂μ) / M) * δ ≤ distance μ φ h v δ := by
  have hi {f : X → ℝ} (hf : Integrable f μ) :
      Integrable (fun x => f x * v x) μ := by
    have hh : ∀ᵐ x ∂μ, ‖v x‖ ≤ M := by simpa only [Real.norm_eq_abs] using hb
    simpa only [mul_comm] using hf.bdd_mul hv.aestronglyMeasurable hh
  have he : (∫ x, -(φ x - δ * v x) * v x ∂μ) =
      δ * (∫ x, v x ^ 2 ∂μ) - (∫ x, φ x * v x ∂μ) := by
    simp only [neg_sub, sub_mul, mul_assoc, sq]
    rw [integral_sub ((hi hv).const_mul _) (hi hφ), integral_const_mul]
  have hu : (∫ x, -(φ x - δ * v x) * v x ∂μ) ≤
      ∫ x, |φ x - δ * v x| * M ∂μ := by
    have hh : Integrable (fun x => φ x - δ * v x) μ := hφ.sub (hv.const_mul _)
    refine integral_mono_ae (hi hh.neg) (hh.abs.mul_const _) ?_
    filter_upwards [hb] with x hx
    exact (le_abs_self _).trans (by rw [abs_mul,abs_neg]; gcongr)
  rw [he, integral_mul_const] at hu
  rw [distance_zero hz, div_mul_eq_mul_div, div_le_iff₀ hm]
  linarith

theorem square_pos (hv : Integrable v μ) (hb : ∀ᵐ x ∂μ, |v x| ≤ M)
    (hn : 0 < ∫ x, |v x| ∂μ) : 0 < ∫ x, v x ^ 2 ∂μ := by
  have hh : ∀ᵐ x ∂μ, ‖v x‖ ≤ M := by simpa only [Real.norm_eq_abs] using hb
  have hi : Integrable (fun x => v x ^ 2) μ := by
    simpa only [sq] using hv.bdd_mul hv.aestronglyMeasurable hh
  by_contra! h
  have he := le_antisymm h (integral_nonneg fun _ => sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he
  have hp : (∫ x, |v x| ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    change v x ^ 2 = 0 at hx
    simp [sq_eq_zero_iff.mp hx]
  exact hn.ne' hp

theorem normalized {v : X → ℝ} (h : 0 < ∫ x, |v x| ∂μ) :
    (∫ x, |v x / (∫ z, |v z| ∂μ)| ∂μ) = 1 := by
  simp only [abs_div, abs_of_pos h, integral_div, div_self h.ne']

theorem infimum {F : Set (X → ℝ)} {c : ℝ} (hne : F.Nonempty)
    (hs : ∀ φ ∈ F, c * δ ≤ distance μ φ h v δ) :
    c * δ ≤ sInf ((fun φ => distance μ φ h v δ) '' F) := by
  apply le_csInf (hne.image _)
  rintro _ ⟨φ,hφ,rfl⟩
  exact hs φ hφ

end AHT.Examples
