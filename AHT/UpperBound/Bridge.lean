import AHT.Core.Model
import AHT.Core.Rates
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Lemma B.5 and the signal inequality in B.13.
D synthesizes a function from the K whitened instruments. The first r
coordinates and the augmented coordinates use D ∘ B and D ∘ Aᵀ. -/
open Submodule
noncomputable section
namespace AHT.Bridge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem synthesis_inclusion {K R J : Type*}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup R] [Module ℝ R]
    [AddCommGroup J] [Module ℝ J] (D : K →ₗ[ℝ] E) (B : R →ₗ[ℝ] K)
    (A : K →ₗ[ℝ] J) (At : J →ₗ[ℝ] K)
    (kept : ∀ x, At (A (B x)) = B x) :
    LinearMap.range (D.comp B) ≤ LinearMap.range (D.comp At) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨A (B x), by simp only [LinearMap.comp_apply, kept]⟩

theorem projection_mono {U V : Submodule ℝ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U ≤ V) (x : E) :
    ‖U.starProjection x‖ ≤ ‖V.starProjection x‖ := by
  have hn := U.norm_orthogonalProjection_apply_le (V.starProjection x)
  rw [orthogonalProjection_starProjection_of_le h] at hn
  exact hn

theorem retained_error {r J w b : ℝ} (hb : 0 < b) (hj : 0 < J) (hw : 0 < w)
    (hr : b * J ≤ r) : r ^ (-w) ≤ b ^ (-w) * J ^ (-w) := by
  rw [← Real.mul_rpow hb.le hj.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hb hj) hr (neg_nonpos.mpr hw.le)

variable {H : Type*} (C : Classes H) (m : H → E)

/-- B.5, taking C₀ b^(-w) as the enlarged approximation constant.
The infimum argument uses no minimizer. -/
theorem sieve_bridge {U V : Submodule ℝ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (inc : U ≤ V)
    {r J w b c C₀ : ℝ} (hb : 0 < b) (hj : 0 < J) (hw : 0 < w)
    (hr : b * J ≤ r) (hc : 0 ≤ c) (hC : 0 ≤ C₀)
    (approximation : ∀ f ∈ C.restricted, c * ‖m f‖ - C₀ * r ^ (-w) ≤ ‖U.starProjection (m f)‖)
    {S : Set H} (hs : S.Nonempty) (sub : S ⊆ C.restricted) :
    (∀ f ∈ C.restricted, c * ‖m f‖ - (C₀ * b ^ (-w)) * J ^ (-w) ≤ ‖V.starProjection (m f)‖) ∧
    c * C.separation m - (C₀ * b ^ (-w)) * J ^ (-w) ≤
      sInf ((fun f => ‖V.starProjection (m f)‖) '' S) := by
  have h (f : H) (hf : f ∈ C.restricted) :
      c * ‖m f‖ - (C₀ * b ^ (-w)) * J ^ (-w) ≤ ‖V.starProjection (m f)‖ := by
    rw [mul_assoc C₀]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (retained_error hb hj hw hr) hC) _).trans
      ((approximation f hf).trans (projection_mono inc _))
  refine ⟨h, le_csInf (hs.image _) ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (sub_le_sub (mul_le_mul_of_nonneg_left
    (C.separation_le m (sub hf)) hc) le_rfl).trans (h f (sub hf))

theorem inverse_dimension {δ w J : ℝ} (hd : 0 < δ) (hw : 0 < w)
    (hj : δ ^ (-(1 / w)) ≤ J) : J ^ (-w) ≤ δ := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd _) hj (neg_nonpos.mpr hw.le)
  rw [← Real.rpow_mul hd.le, neg_mul_neg, div_mul_cancel₀ _ hw.ne', Real.rpow_one] at h
  exact h

theorem selected_signal {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {δ w J c B M : ℝ} (hd : 0 < δ) (hw : 0 < w) (hc : 0 < c) (hB : 0 ≤ B)
    (hj : δ ^ (-(1 / w)) ≤ J)
    (bridge : ∀ f ∈ C.restricted, c * ‖m f‖ - B * J ^ (-w) ≤ ‖V.starProjection (m f)‖)
    (alt : M * δ / c ≤ C.separation m) {f : H} (hf : f ∈ C.restricted) :
    (M - B) * δ ≤ ‖V.starProjection (m f)‖ := by
  have hs := (div_le_iff₀' hc).mp (alt.trans (C.separation_le m hf))
  rw [sub_mul]
  exact (sub_le_sub hs (mul_le_mul_of_nonneg_left (inverse_dimension hd hw hj) hB)).trans
    (bridge f hf)

end AHT.Bridge
