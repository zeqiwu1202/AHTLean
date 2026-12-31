import AHT.Common.Pairing.LocalSpaces

/-! # A coefficient lower bound gives a test in the original function norm -/

namespace AHT.Common.Pairing
noncomputable section

open Matrix Submodule
open scoped RealInnerProductSpace

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {m n : ℕ} {b C D : ℝ}

def familySize (X : Fin n → H) := ∑ j, ‖X j‖

theorem family_norm (X : Fin n → H) (v : Vec n) :
    ‖∑ j, v j • X j‖ ≤ familySize X * ‖v‖ := by
  unfold familySize
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

theorem form_coefficients (T : H →L[ℝ] G) (X : Fin n → H) (Y : Fin m → G)
    (M : Mat m n) (h : ∀ i j, M i j = ⟪T (X j),Y i⟫) (v : Vec n) (w : Vec m) :
    ⟪T (∑ j, v j • X j),∑ i, w i • Y i⟫ = ⟪M.toLpLin 2 2 v,w⟫ := by
  simp only [map_sum,map_smul,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct,Matrix.toLpLin_apply,star_trivial,dotProduct,
    Matrix.mulVec,← Finset.mul_sum,h]
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·)
    (Finset.sum_congr rfl fun j _ => mul_comm _ _)

set_option maxHeartbeats 350000 in
theorem local_test (T : H →L[ℝ] G) (X : Fin n → H) (Y : Fin m → G)
    (M : Mat m n) (h : ∀ i j, M i j = ⟪T (X j),Y i⟫)
    (hC : 0 < C) (hD : 0 < D) (hx : familySize X ≤ C) (hy : familySize Y ≤ D)
    (hb : 0 < b) (hm : ∀ v : Vec n, b * ‖v‖ ≤ ‖M.toLpLin 2 2 v‖) :
    ∀ x ∈ span ℝ (Set.range X), ∃ y ∈ span ℝ (Set.range Y),
      ‖y‖ ≤ ‖x‖ ∧ b / (C*D) * ‖x‖^2 ≤ ⟪T x,y⟫ := by
  intro x hx'
  by_cases he : x = 0
  · exact ⟨0,Submodule.zero_mem _,by simp [he]⟩
  obtain ⟨z,hz⟩ := (mem_span_range_iff_exists_fun ℝ).mp hx'
  let v : Vec n := WithLp.toLp _ z
  let w := M.toLpLin 2 2 v
  let y := ∑ i, w i • Y i
  have hs : ∑ j, v j • X j = x := hz
  have hxy : ⟪T x,y⟫ = ‖w‖^2 := by
    unfold y
    rw [← hs,form_coefficients T X Y M h]
    exact real_inner_self_eq_norm_sq w
  have hv : ‖x‖ ≤ C*‖v‖ := by
    rw [← hs]
    exact (family_norm X v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hw : b*‖x‖ ≤ C*‖w‖ := calc
    _ ≤ b * (C*‖v‖) := mul_le_mul_of_nonneg_left hv hb.le
    _ = C*(b*‖v‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm v) hC.le
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr he
  have hw' : 0 < ‖w‖ :=
    pos_of_mul_pos_right ((mul_pos hb hp).trans_le hw) hC.le

  let r := ‖x‖ / (D*‖w‖)
  have hr : 0 ≤ r := div_nonneg hp.le (mul_pos hD hw').le
  refine ⟨r • y,Submodule.smul_mem _ _ ?_,?_,?_⟩
  · exact (mem_span_range_iff_exists_fun ℝ).mpr ⟨w.ofLp,rfl⟩
  · rw [norm_smul,Real.norm_of_nonneg hr]
    have hy' : ‖y‖ ≤ D*‖w‖ :=
      (family_norm Y w).trans (mul_le_mul_of_nonneg_right hy hw'.le)
    exact (mul_le_mul_of_nonneg_left hy' hr).trans_eq
      (div_mul_cancel₀ _ (mul_pos hD hw').ne')
  · rw [real_inner_smul_right,hxy]
    calc
      _ = (b*‖x‖)*(‖x‖/(C*D)) := by ring
      _ ≤ (C*‖w‖)*(‖x‖/(C*D)) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = r * ‖w‖^2 := by unfold r; field_simp

end
end AHT.Common.Pairing
