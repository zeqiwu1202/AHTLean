import AHT.Core.Singular

/-! Lemma B.3. A row frame V is represented by the isometry U = Vᵀ.
The ambient dimensions may differ. Both frames have the same domain. -/
open ContinuousLinearMap Real
noncomputable section
namespace AHT.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [CompleteSpace F]

abbrev synth (U : E →ₗᵢ[ℝ] F) := U.toContinuousLinearMap
def analysisMap (U : E →ₗᵢ[ℝ] F) := adjoint (synth U)
def projector (U : E →ₗᵢ[ℝ] F) := (synth U).comp (analysisMap U)
def residual (U : E →ₗᵢ[ℝ] F) := ContinuousLinearMap.id ℝ F - projector U
def gap (U V : E →ₗᵢ[ℝ] F) := (residual U).comp (synth V)
def overlap (U V : E →ₗᵢ[ℝ] F) := (analysisMap U).comp (synth V)

theorem analysis_synth (U : E →ₗᵢ[ℝ] F) (x : E) : analysisMap U (U x) = x :=
  DFunLike.congr_fun (U.adjoint_comp_self) x

theorem projector_synth (U : E →ₗᵢ[ℝ] F) (x : E) : projector U (U x) = U x := by
  change U (analysisMap U (U x)) = _
  rw [analysis_synth]

theorem residual_synth (U : E →ₗᵢ[ℝ] F) (x : E) : residual U (U x) = 0 := by
  change U x - projector U (U x) = _
  rw [projector_synth, sub_self]

theorem adjoint_residual (U : E →ₗᵢ[ℝ] F) : adjoint (residual U) = residual U := by
  unfold residual projector analysisMap
  rw [map_sub, adjoint_comp, adjoint_adjoint, adjoint_id]

theorem split_norm (U : E →ₗᵢ[ℝ] F) (x : F) :
    ‖residual U x‖^2 + ‖analysisMap U x‖^2 = ‖x‖^2 := by
  change ‖x - U (analysisMap U x)‖^2 + _ = _
  have hi : inner ℝ x (U (analysisMap U x)) = ‖analysisMap U x‖^2 :=
    (adjoint_inner_left (synth U) (analysisMap U x) x).symm.trans (real_inner_self_eq_norm_sq _)
  rw [norm_sub_sq_real, hi, U.norm_map]
  ring

theorem residual_contraction (U : E →ₗᵢ[ℝ] F) (x : F) : ‖residual U x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by linarith [split_norm U x, sq_nonneg ‖analysisMap U x‖]) (norm_nonneg _)

theorem residual_orthogonal (U : E →ₗᵢ[ℝ] F) (x : F) (y : E) :
    inner ℝ (residual U x) (U y) = 0 := by
  rw [← adjoint_residual U, adjoint_inner_left, residual_synth, inner_zero_right]

theorem gap_adjoint (U V : E →ₗᵢ[ℝ] F) :
    adjoint (gap U V) = (analysisMap V).comp (residual U) := by
  unfold gap analysisMap
  rw [adjoint_comp, adjoint_residual]

theorem overlap_adjoint (U V : E →ₗᵢ[ℝ] F) : adjoint (overlap U V) = overlap V U := by
  unfold overlap analysisMap
  rw [adjoint_comp, adjoint_adjoint]

theorem gap_pythagoras (U V : E →ₗᵢ[ℝ] F) (x : E) :
    ‖gap U V x‖^2 + ‖overlap U V x‖^2 = ‖x‖^2 :=
  (split_norm U (V x)).trans (by rw [V.norm_map])

variable [Nontrivial E]

theorem gap_norm (U V : E →ₗᵢ[ℝ] F) :
    ‖gap U V‖ = √(1 - minStretch (overlap U V)^2) := by
  obtain ⟨x,hx,he⟩ := minStretch_attained (overlap U V)
  have hd : 1 - minStretch (overlap U V)^2 = ‖gap U V x‖^2 := by
    have hh := gap_pythagoras U V x
    rw [hx, ← he, one_pow] at hh
    linarith
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
    intro y
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by rw [hd]; exact sq_nonneg _)]
    have hh := pow_le_pow_left₀ (mul_nonneg (minStretch_nonneg _) (norm_nonneg _))
      (minStretch_le (overlap U V) y) 2
    rw [mul_pow] at hh
    nlinarith [gap_pythagoras U V y]
  · rw [hd, Real.sqrt_sq (norm_nonneg _)]
    simpa only [hx, mul_one] using (gap U V).le_opNorm x

theorem gap_symm (U V : E →ₗᵢ[ℝ] F) : ‖gap V U‖ = ‖gap U V‖ := by
  rw [gap_norm, gap_norm U V, ← overlap_adjoint U V, minStretch_adjoint]


omit [Nontrivial E] in
theorem residual_twice (U : E →ₗᵢ[ℝ] F) (x : F) : residual U (residual U x) = residual U x := by
  change residual U (x - U (analysisMap U x)) = _
  rw [map_sub, residual_synth, sub_zero]

/- Orthogonal splitting of the projection difference, pointwise. -/
omit [Nontrivial E] in
theorem diff_pythagoras (U V : E →ₗᵢ[ℝ] F) (x : F) :
    ‖(projector V - projector U) x‖^2 =
    ‖gap U V (analysisMap V x)‖^2 + ‖adjoint (gap V U) (residual V x)‖^2 := by
  let y := adjoint (gap V U) (residual V x)
  have hy : U y = projector U (x - projector V x) := by
    unfold y
    rw [gap_adjoint, comp_apply, residual_twice]
    rfl
  have he : (projector V - projector U) x = residual U (projector V x) - U y := by
    rw [hy, sub_apply, map_sub]
    change _ = (projector V x - projector U (projector V x)) - _
    abel
  rw [he, norm_sub_sq_real, residual_orthogonal, U.norm_map, mul_zero, sub_zero]
  rfl

def firstBlock (U V : E →ₗᵢ[ℝ] F) := (projector U).comp ((residual V).comp (projector U))
def secondBlock (U V : E →ₗᵢ[ℝ] F) := (residual U).comp ((projector V).comp (residual U))

omit [Nontrivial E] in
theorem square_blocks (U V : E →ₗᵢ[ℝ] F) :
    (projector V - projector U).comp (projector V - projector U) =
      firstBlock U V + secondBlock U V := by
  have hp (W : E →ₗᵢ[ℝ] F) (x) : projector W (projector W x) = projector W x :=
    projector_synth W (analysisMap W x)
  apply ContinuousLinearMap.ext
  intro x
  simp only [firstBlock,secondBlock,residual,comp_apply,id_apply,sub_apply,add_apply,map_sub,hp]
  abel

omit [Nontrivial E] in
theorem block_norms (U V : E →ₗᵢ[ℝ] F) :
    ‖firstBlock U V‖ = ‖gap V U‖^2 ∧ ‖secondBlock U V‖ = ‖gap U V‖^2 := by
  let A := (gap V U).comp (analysisMap U)
  have ha : ‖A‖ = ‖gap V U‖ := by
    apply le_antisymm
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro x
      exact ((gap V U).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (le_of_sq_le_sq (by change ‖analysisMap U x‖^2 ≤ ‖x‖^2; linarith [split_norm U x,sq_nonneg ‖residual U x‖])
          (norm_nonneg _)) (norm_nonneg _))
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa only [A,comp_apply,analysis_synth,U.norm_map] using A.le_opNorm (U x)
  have h1 : firstBlock U V = (adjoint A).comp A := by
    unfold A
    rw [adjoint_comp,gap_adjoint,show adjoint (analysisMap U) = synth U by
      rw [analysisMap,adjoint_adjoint]]
    apply ContinuousLinearMap.ext
    intro x
    simp only [comp_apply,gap,residual_twice]
    rfl
  have h2 : secondBlock U V = (adjoint (adjoint (gap U V))).comp (adjoint (gap U V)) := by
    rw [adjoint_adjoint,gap_adjoint]
    rfl
  rw [h1,h2,norm_adjoint_comp_self,norm_adjoint_comp_self,adjoint.norm_map,ha,pow_two,pow_two]
  exact ⟨rfl,rfl⟩

omit [Nontrivial E] in
theorem block_max (U V : E →ₗᵢ[ℝ] F) :
    ‖firstBlock U V + secondBlock U V‖ = max ‖firstBlock U V‖ ‖secondBlock U V‖ := by
  let P := projector U
  let R := residual U
  let A := firstBlock U V
  let B := secondBlock U V
  have hp (x) : P (P x) = P x := projector_synth U (analysisMap U x)
  have ha (x) : (A+B) (P x) = A x := by
    change P (residual V (P (P x))) + R (projector V (R (P x))) = _
    rw [hp,show R (P x) = 0 from residual_synth U _,map_zero,map_zero,add_zero]
    rfl
  have hb (x) : (A+B) (R x) = B x := by
    change P (residual V (P (R x))) + R (projector V (residual U (residual U x))) = _
    rw [residual_twice,show P (R x) = 0 by change P (x-P x) = _; rw [map_sub,hp,sub_self],
      map_zero,map_zero,zero_add]
    rfl
  have hsplit (x) : ‖P x‖^2 + ‖R x‖^2 = ‖x‖^2 := by
    rw [add_comm,show ‖P x‖ = ‖analysisMap U x‖ from U.norm_map _]
    exact split_norm U x
  let M := max ‖A‖ ‖B‖
  have hm : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  change ‖A+B‖ = M
  apply le_antisymm
  · apply opNorm_le_bound _ hm
    intro x
    have hu := ((A.le_opNorm (P x)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ ‖B‖) (norm_nonneg _)))
    have hv := ((B.le_opNorm (R x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ‖A‖ _) (norm_nonneg _)))
    rw [show A (P x) = A x by unfold A firstBlock; simp only [comp_apply]; rw [show projector U (P x) = P x from hp x]] at hu
    rw [show B (R x) = B x by unfold B secondBlock R; simp only [comp_apply,residual_twice]] at hv
    have he : inner ℝ (B x) (A x) = 0 := residual_orthogonal U _ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_apply,add_comm,norm_add_sq_real,he,mul_zero,add_zero]
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (pow_le_pow_left₀ (norm_nonneg _) hu 2)).trans_eq ?_
    change (M * ‖R x‖)^2 + (M * ‖P x‖)^2 = _
    rw [mul_pow,mul_pow,mul_pow,←mul_add,add_comm (‖R x‖^2),hsplit]
  · apply max_le
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro x
      rw [← ha]
      exact ((A+B).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (le_of_sq_le_sq (by linarith [hsplit x,sq_nonneg ‖R x‖]) (norm_nonneg _)) (norm_nonneg _))
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro x
      rw [← hb]
      exact ((A+B).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (residual_contraction U _) (norm_nonneg _))

theorem projector_difference (U V : E →ₗᵢ[ℝ] F) :
    ‖projector V - projector U‖ = ‖gap U V‖ := by
  have hp (W : E →ₗᵢ[ℝ] F) : adjoint (projector W) = projector W := by
    rw [projector,analysisMap,adjoint_comp,adjoint_adjoint]
  have hh := norm_adjoint_comp_self (projector V - projector U)
  rw [map_sub,hp,hp,square_blocks,block_max,(block_norms U V).1,(block_norms U V).2,
    gap_symm,max_self,←pow_two] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh.symm

end AHT.Spectral
