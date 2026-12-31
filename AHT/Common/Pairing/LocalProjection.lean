import AHT.Common.Geometry.Projection
import AHT.Common.Pairing.Permutations

/-! # From the local lower bound to both projection inequalities -/

namespace AHT.Common.Pairing
noncomputable section

open scoped RealInnerProductSpace

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] {c b : ℝ}

theorem averaging_lower (A : Submodule ℝ H) [A.HasOrthogonalProjection]
    (hc : c ≤ 1) (x : H) :
    c * ‖x‖ ≤ ‖c • x + (1-c) • A.starProjection x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 ≤ ⟪A.starProjection x,x⟫ :=
    (sq_nonneg ‖A.orthogonalProjection x‖).trans_eq
      (A.re_inner_starProjection_eq_normSq x).symm
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  refine le_trans ?_ ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,sq,mul_assoc]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hc) hp)

/-- The origin cube is left unchanged. On its complement A averages
only within whole rings, hence it is an orthogonal projection there. -/
theorem mixed_energy (A : Submodule ℝ H) [A.HasOrthogonalProjection]
    (hc : 0 ≤ c) (hc' : c ≤ 1) (x u v : H) (he : ‖x‖^2 = ‖u‖^2 + ‖v‖^2) :
    c^2 * ‖x‖^2 ≤ ‖u‖^2 + ‖c • v + (1-c) • A.starProjection v‖^2 := by
  rw [he,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hc') _)
    (pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (averaging_lower A hc' v) _)

variable {I : Type*} [Fintype I] (W : Submodule ℝ L) [W.HasOrthogonalProjection]

theorem orthogonal_tests (y : L) (w : I → L) (hw : ∀ i, w i ∈ W)
    (ho : ∀ i j, i ≠ j → ⟪w i,w j⟫ = 0)
    (he : ∀ i, ⟪y,w i⟫ = ‖w i‖^2) :
    ∑ i, ‖w i‖^2 ≤ ‖W.starProjection y‖^2 := by
  classical
  let z := ∑ i, w i
  have hz : z ∈ W := W.sum_mem fun i _ => hw i
  have hn : ‖z‖^2 = ∑ i, ‖w i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold z
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum,Finset.sum_eq_single i,real_inner_self_eq_norm_sq]
    · exact fun j _ h => ho i j h.symm
    · simp
  have hi : ⟪W.starProjection y,z⟫ = ‖z‖^2 := by
    refine (Submodule.inner_orthogonalProjection_eq_of_mem_right (⟨z,hz⟩ : W) y).trans ?_
    change ⟪y,z⟫ = _
    rw [hn]
    unfold z
    simp only [inner_sum,he]
  rw [← hn]
  by_cases hz' : z = 0
  · rw [hz',norm_zero]; exact pow_le_pow_left₀ le_rfl (norm_nonneg _) _
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz')
  rw [← sq,← hi]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

variable {rows cols : I → ℕ}

/-- Both forward and reverse pairings use this statement. Local vectors
include the square root of the cube mass. Test frames are extended by
zero and scaled to be isometries in the global norm. -/
theorem pairs_of_local (T : H →L[ℝ] L) (U : Submodule ℝ H)
    (A : Submodule ℝ H) [A.HasOrthogonalProjection]
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : 0 ≤ b)
    (N : ∀ i, Mat (rows i) (cols i))
    (hN : ∀ i (v : EuclideanSpace ℝ (Fin (cols i))), b * ‖v‖ ≤ ‖(N i).toLpLin 2 2 v‖)
    (frame : ∀ i, EuclideanSpace ℝ (Fin (rows i)) →ₗᵢ[ℝ] L)
    (hw : ∀ i v, frame i v ∈ W) (ho : ∀ i j, i ≠ j → ∀ v w, ⟪frame i v,frame j w⟫ = 0)
    (hlocal : ∀ x ∈ U, ∃ (u v : H) (z : ∀ i, EuclideanSpace ℝ (Fin (cols i))),
      ‖x‖^2 = ‖u‖^2 + ‖v‖^2 ∧
      ‖u‖^2 + ‖c • v + (1-c) • A.starProjection v‖^2 = ∑ i, ‖z i‖^2 ∧
      ∀ i w, ⟪T x,frame i w⟫ = ⟪(N i).toLpLin 2 2 (z i),w⟫) :
    AHT.Common.Geometry.Pairs T U W (c*b) := by
  intro x hx
  obtain ⟨u,v,z,he,hf,hg⟩ := hlocal x hx
  let w := fun i => (N i).toLpLin 2 2 (z i)
  have hp := orthogonal_tests W (T x) (fun i => frame i (w i)) (fun i => hw _ _)
    (fun i j h => ho i j h _ _)
    (by intro i; rw [hg,real_inner_self_eq_norm_sq,(frame i).norm_map])
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hE := (mixed_energy A hc hc' x u v he).trans_eq hf
  rw [mul_comm c b,mul_assoc,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left hE (sq_nonneg b)).trans (le_trans ?_ hp)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow,(frame i).norm_map]
  exact pow_le_pow_left₀ (mul_nonneg hb (norm_nonneg _)) (hN i _) _

end
end AHT.Common.Pairing
