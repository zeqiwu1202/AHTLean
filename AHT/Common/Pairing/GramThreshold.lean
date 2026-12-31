import AHT.Common.Pairing.Determinant
import Mathlib.Analysis.Matrix.PosDef

/-! The determinant cutoff for a contraction in orthonormal coordinates. -/
noncomputable section
namespace AHT.Common.Pairing
open Matrix
open scoped RealInnerProductSpace
variable {m n : ℕ} (N : Mat m n)

theorem gram_inner (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪(Nᵀ*N).toLpLin 2 2 x,y⟫ = ⟪N.toLpLin 2 2 x,N.toLpLin 2 2 y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,toLpLin_apply,star_trivial]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,transpose_transpose]

theorem gram_spectrum (hc : ∀ x : EuclideanSpace ℝ (Fin n), ‖N.toLpLin 2 2 x‖ ≤ ‖x‖) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ),
      (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ gramDet N = ∏ i, a i ∧
      ∀ i, (Nᵀ*N).toLpLin 2 2 (b i) = a i • b i := by
  have h : IsHermitian (Nᵀ*N) := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_transpose]
  let b := h.eigenvectorBasis
  have hv (i : Fin n) : (Nᵀ*N).toLpLin 2 2 (b i) = h.eigenvalues i • b i := by
    rw [toLpLin_apply,h.mulVec_eigenvectorBasis]
    rfl
  refine ⟨b,h.eigenvalues,fun i => ?_,by simpa [gramDet] using h.det_eq_prod_eigenvalues,hv⟩
  have he := gram_inner N (b i) (b i)
  rw [hv,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    b.orthonormal.1 i,one_pow,mul_one] at he
  rw [he]
  exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ((hc _).trans_eq (b.orthonormal.1 i))⟩

theorem gram_det_min (hc : ∀ x : EuclideanSpace ℝ (Fin n), ‖N.toLpLin 2 2 x‖ ≤ ‖x‖) (x : EuclideanSpace ℝ (Fin n)) :
    |gramDet N| * ‖x‖^2 ≤ ‖N.toLpLin 2 2 x‖^2 := by
  obtain ⟨b,a,ha,hd,he⟩ := gram_spectrum N hc
  have hle (i : Fin n) : |gramDet N| ≤ a i := by
    rw [hd,abs_of_nonneg (Finset.prod_nonneg (fun k _ => (ha k).1)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_left (ha i).1 (Finset.prod_le_one
      (fun k _ => (ha k).1) (fun k _ => (ha k).2))
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← gram_inner,
    ← b.sum_inner_mul_inner x x,← b.sum_inner_mul_inner _ x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [gram_inner,real_inner_comm _ (N.toLpLin 2 2 x),← gram_inner,he,real_inner_smul_left,
    real_inner_comm (b i) x,mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle i) (mul_self_nonneg _)

theorem gram_failure (hc : ∀ x : EuclideanSpace ℝ (Fin n), ‖N.toLpLin 2 2 x‖ ≤ ‖x‖)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} (h : ‖N.toLpLin 2 2 x‖ < ε * ‖x‖) :
    |gramDet N| < ε^2 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖x‖)
  rw [← mul_pow]
  exact (gram_det_min N hc x).trans_lt (pow_lt_pow_left₀ h (norm_nonneg _) (by decide))

end AHT.Common.Pairing

namespace AHT.Common.Pairing
/-- The fixed linear change from the original spans to orthonormal
coordinates, including the implication needed to transport the rank witness. -/
structure OrthoChart {T : Type} {m n : ℕ} (N : T → Mat m n) where
  rows : ℕ
  cols : ℕ
  change : Mat m n →ₗ[ℝ] Mat rows cols
  rank : ∀ t, Function.Injective (N t).mulVec → Function.Injective (change (N t)).mulVec
  contract : ∀ t (x : EuclideanSpace ℝ (Fin cols)), ‖(change (N t)).toLpLin 2 2 x‖ ≤ ‖x‖

end AHT.Common.Pairing
