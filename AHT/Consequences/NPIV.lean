import AHT.Geometry.Criterion
import AHT.Raw.Transform
import AHT.Size.Transfer

/-! # Algebra of the NPIV and general-score statistic

Each row is the observed score times the selected whitened instrument vector.
The statistic is defined when the empirical second moment matrix has positive Frobenius norm.
-/

namespace AHT.Consequences.NPIV
noncomputable section

open Spectral Covariance ContinuousLinearMap InnerProductSpace Finset Real Size.Transfer
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

def gram (v : Fin n → E) := empirical v v id

theorem gram_apply (v : Fin n → E) (x : E) :
    gram v x = (n:ℝ)⁻¹ • ∑ i, ⟪v i,x⟫ • v i := by
  simp only [gram,empirical,observation,id_eq,smul_apply,ContinuousLinearMap.sum_apply,rankOne_apply]

def fitCriterion (v : Fin n → E) := ‖avg v‖^2

variable [FiniteDimensional ℝ E]

def normalization (v : Fin n → E) := √(frobSq (gram v))

def statistic (v : {v : Fin n → E // 0 < normalization v}) :=
  offDiag v.val 1 / normalization v.val

theorem normalization_sq (v : Fin n → E) :
    normalization v ^ 2 = ((n:ℝ)⁻¹)^2 * ∑ i, ∑ j, ⟪v i,v j⟫^2 := by
  let b := stdOrthonormalBasis ℝ E
  have h (k) : ‖gram v (b k)‖^2 =
      ((n:ℝ)⁻¹)^2 * ∑ i, ∑ j, ⟪v i,b k⟫ * ⟪b k,v j⟫ * ⟪v i,v j⟫ := by
    rw [gram_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq]
    congr 1
    rw [sum_inner]
    apply sum_congr rfl
    intro i _
    rw [inner_sum]
    apply sum_congr rfl
    intro j _
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (b k) (v j),mul_assoc]
  rw [normalization,Real.sq_sqrt (frobSq_nonneg _),frobSq]
  change ∑ k, ‖gram v (b k)‖^2 = _
  simp_rw [h]
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,b.sum_inner_mul_inner,sq]

theorem statistic_fast (v : Fin n → E) (hv : 0 < normalization v) :
    statistic ⟨v,hv⟩ = (‖∑ i, v i‖^2 - ∑ i, ‖v i‖^2) / ((n:ℝ) * normalization v) := by
  rw [statistic,delete_diag,← sub_div,div_div]
  simp only [one_apply,real_inner_self_eq_norm_sq]

theorem statistic_fit (hn : 0 < n) (v : Fin n → E) (hv : 0 < normalization v) :
    statistic ⟨v,hv⟩ = ((n:ℝ) * fitCriterion v - (∑ i, ‖v i‖^2) / n) / normalization v := by
  rw [statistic,delete_diag_mean hn,fitCriterion]
  simp only [one_apply,real_inner_self_eq_norm_sq]

def rows (r : Fin n → ℝ) (b : Fin n → F) (A : F →L[ℝ] E) (i : Fin n) :=
  r i • A (b i)

theorem expanded (r : Fin n → ℝ) (b : Fin n → F) (A : F →L[ℝ] E)
    (hv : 0 < normalization (rows r b A)) :
    statistic ⟨rows r b A,hv⟩ =
      (∑ i, ∑ j ∈ univ.erase i, r i * r j * ⟪A (b i),A (b j)⟫) /
        ((n:ℝ) * normalization (rows r b A)) := by
  simp only [statistic,Size.Transfer.offDiag,div_div,rows,one_apply,real_inner_smul_left,
    real_inner_smul_right,mul_assoc,mul_left_comm]

variable [FiniteDimensional ℝ F]

theorem projected_gram (r : Fin n → ℝ) (b : Fin n → F) (A : F →L[ℝ] E) :
    gram (rows r b A) = A.comp ((((n:ℝ)⁻¹ • ∑ i, (r i)^2 • rankOne ℝ (b i) (b i)) :
      F →L[ℝ] F).comp (adjoint A)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [gram_apply,rows,comp_apply,smul_apply,ContinuousLinearMap.sum_apply,rankOne_apply,
    real_inner_smul_left,adjoint_inner_right,map_smul,map_sum,smul_smul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring_nf

end
end AHT.Consequences.NPIV
