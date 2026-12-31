import AHT.Common.Pairing.MatrixSelection
import AHT.Common.Pairing.WalshRank

/-! # Full local variations, including the nonzero-mean row -/

namespace AHT.Common.Pairing
noncomputable section

open Module
open scoped RealInnerProductSpace
open Matrix

variable {K E F G V H : Type} [Fintype K] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]

/-- Forward orientation uses Matrix.toLin'. Reverse orientation uses
the same equivalence after transposition. -/
def reverse {I J : Type} [DecidableEq I] [Fintype I] :
    Matrix I J ℝ ≃ₗ[ℝ] ((I → ℝ) →ₗ[ℝ] (J → ℝ)) :=
  (Matrix.transposeLinearEquiv _ _ _ _).trans Matrix.toLin'

def perturbation (D : V ≃ₗ[ℝ] (F →ₗ[ℝ] G))
    (A : K → G →ₗ[ℝ] H) (B : K → E →ₗ[ℝ] F) :
    (K → V) →ₗ[ℝ] (E →ₗ[ℝ] H) where
  toFun z := ∑ i, (A i).comp ((D (z i)).comp (B i))
  map_add' := by
    intro z y
    simp only [Pi.add_apply,map_add,LinearMap.add_comp,LinearMap.comp_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c z
    simp only [Pi.smul_apply,map_smul,LinearMap.smul_comp,LinearMap.comp_smul,Finset.smul_sum,
      RingHom.id_apply]

variable {m n : ℕ}

theorem variation_of_pencil (M : Mat m n) (D : V ≃ₗ[ℝ] (F →ₗ[ℝ] G))
    (A : K → G →ₗ[ℝ] (Fin m → ℝ)) (B : K → (Fin n → ℝ) →ₗ[ℝ] F)
    (h : ∃ z, Function.Injective (pencil M.toLin' A B z)) :
    ∃ L : (K → V) →ₗ[ℝ] Mat m n, (∃ z, Function.Injective (M + L z).mulVec) ∧
      ∀ z, (M + L z).toLin' = pencil M.toLin' A B (fun i => D (z i)) := by
  let L := LinearMap.toMatrix'.toLinearMap.comp (perturbation D A B)
  have ht (z : K → V) : (M + L z).toLin' = pencil M.toLin' A B (fun i => D (z i)) := by
    rw [map_add]
    unfold L
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.toLin'_toMatrix']
    rfl
  obtain ⟨z,hz⟩ := h
  refine ⟨L,⟨fun i => D.symm (z i),?_⟩,ht⟩
  change Function.Injective ((M + L (fun i => D.symm (z i))).toLin')
  simpa only [ht,LinearEquiv.apply_symm_apply] using hz

end
end AHT.Common.Pairing
