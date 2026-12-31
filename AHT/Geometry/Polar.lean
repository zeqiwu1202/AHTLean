import AHT.Geometry.Root

/-! Polar factor and orthogonal alignment of two row bases. -/
noncomputable section
open ContinuousLinearMap Real
namespace AHT.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [CompleteSpace F]

theorem polar {A : E →L[ℝ] F} (hi : Function.Injective A) :
    ∃ (U : E →ₗᵢ[ℝ] F) (D : E →L[ℝ] E), D.IsPositive ∧
      Function.Bijective D ∧ D.comp D = (adjoint A).comp A ∧
      A = (synth U).comp D ∧ Set.range A = Set.range U := by
  obtain ⟨D,hd,he⟩ := positive_root (isPositive_adjoint_comp_self A)
  have hn (x : E) : ‖D x‖ = ‖A x‖ := by
    have h : ‖D x‖^2 = ‖A x‖^2 := by
      rw [root_norm hd, ← comp_apply, he, comp_apply, adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hj : Function.Injective D := by
    intro x y h
    have ht := hn (x-y)
    rw [map_sub, h, sub_self, norm_zero, map_sub] at ht
    exact hi (sub_eq_zero.mp (norm_eq_zero.mp ht.symm))
  obtain ⟨R,hr,hl⟩ := inverse_pair D hj
  let U : E →ₗᵢ[ℝ] F :=
    ⟨(A.comp R).toLinearMap, fun x => by
      change ‖A (R x)‖ = _
      rw [← hn,hr]⟩
  have hu (x : E) : A x = U (D x) := by change _ = A (R (D x)); rw [hl]
  refine ⟨U,D,hd,⟨hj,fun x => ⟨_, hr x⟩⟩, he, ContinuousLinearMap.ext hu, ?_⟩
  exact Set.Subset.antisymm (Set.range_subset_iff.mpr fun x => ⟨D x, (hu x).symm⟩)
    (Set.range_subset_iff.mpr fun x => ⟨R x, rfl⟩)

/-- QᵀA is positive and invertible. The orthogonal Q is unique. -/
def positiveAlignment (A : E →L[ℝ] E) (Q : E →ₗᵢ[ℝ] E) :=
  ((analysisMap Q).comp A).IsPositive ∧ Function.Bijective ((analysisMap Q).comp A)

theorem polar_error {A : E →L[ℝ] E} (hi : Function.Injective A) :
    ∃ U : E →ₗᵢ[ℝ] E, positiveAlignment A U ∧
      (∀ V, positiveAlignment A V → V = U) ∧
      ‖synth U - A‖ ≤ ‖(adjoint A).comp A - 1‖ := by
  obtain ⟨U,D,hd,hb,he,ha,_⟩ := polar hi
  have hud : (analysisMap U).comp A = D := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ha,comp_apply,comp_apply]
    exact analysis_synth U (D x)
  refine ⟨U,by unfold positiveAlignment; rw [hud]; exact ⟨hd,hb⟩,?_,?_⟩
  · intro V hv
    let R := (analysisMap V).comp A
    have hs : Function.Surjective V := LinearMap.surjective_of_injective
      (f := V.toLinearMap) V.injective
    have hvx (x) : V (R x) = A x := by
      change V (analysisMap V (A x)) = _
      obtain ⟨y,hy⟩ := hs (A x)
      rw [←hy,analysis_synth]
    have hr : R.comp R = (adjoint A).comp A := by
      calc
        _ = (adjoint R).comp R := by rw [adjoint_positive (show R.IsPositive from hv.1)]
        _ = _ := by
          have hr' : adjoint R = (adjoint A).comp (synth V) := by
            unfold R analysisMap
            rw [adjoint_comp,adjoint_adjoint]
          apply ContinuousLinearMap.ext
          intro x
          rw [hr',comp_apply,comp_apply,comp_apply]
          exact congrArg (adjoint A) (hvx x)
    have hu : D = R := root_unique hd hv.1 hv.2.1 (he.trans hr.symm)
    ext x
    obtain ⟨y,rfl⟩ := hb.2 x
    exact (congrArg V (DFunLike.congr_fun hu y)).trans
      ((hvx y).trans (DFunLike.congr_fun ha y))
  · rw [← he]
    apply le_trans _ (root_error hd)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [sub_apply, ha, comp_apply]
    change ‖U x - U (D x)‖ ≤ _
    rw [← map_sub, U.norm_map, norm_sub_rev]
    exact (D-1).le_opNorm x

theorem defect (U V : E →ₗᵢ[ℝ] F) :
    (adjoint (overlap U V)).comp (overlap U V) - 1 =
      -(adjoint (gap U V)).comp (gap U V) := by
  rw [overlap_adjoint, gap_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  rw [sub_apply, one_apply, neg_apply, comp_apply, comp_apply, gap, comp_apply,
    comp_apply, residual_twice]
  change analysisMap V (U (analysisMap U (V x))) - x =
    -analysisMap V (V x - U (analysisMap U (V x)))
  rw [map_sub, analysis_synth, neg_sub]

variable [Nontrivial E]

/-- The squared singular-value identity used before choosing the orthogonal factor. -/
theorem overlap_min_sq (U V : E →ₗᵢ[ℝ] F) :
    minStretch (overlap U V)^2 = 1 - ‖gap U V‖^2 := by
  obtain ⟨x,hx,he⟩ := minStretch_attained (overlap U V)
  have hp : 0 ≤ 1 - minStretch (overlap U V)^2 := by
    have hh := gap_pythagoras U V x
    rw [hx,←he,one_pow] at hh
    linarith [sq_nonneg ‖gap U V x‖]
  rw [gap_norm,Real.sq_sqrt hp]
  ring

theorem overlap_injective (U V : E →ₗᵢ[ℝ] F) (h : ‖gap U V‖ < 1) :
    Function.Injective (overlap U V) := by
  have hp : 0 < minStretch (overlap U V)^2 := by
    rw [overlap_min_sq]
    nlinarith [norm_nonneg (gap U V)]
  apply injective_of_pos
  exact lt_of_le_of_ne (minStretch_nonneg _) (by intro he; rw [← he] at hp; norm_num at hp)

theorem align (U V : E →ₗᵢ[ℝ] F) (h : ‖projector V - projector U‖ < 1) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, positiveAlignment (overlap V U) Q.toLinearIsometry ∧
      (∀ Z, positiveAlignment (overlap V U) Z → Z = Q.toLinearIsometry) ∧
      ‖(synth V).comp Q.toContinuousLinearEquiv.toContinuousLinearMap - synth U‖ ≤
      √2 * ‖projector V - projector U‖ := by
  rw [projector_difference, ← gap_symm] at h ⊢
  obtain ⟨Q,hpos,hunique,hq⟩ := polar_error (overlap_injective V U h)
  rw [defect, norm_neg] at hq
  have hu : ‖synth Q - overlap V U‖ ≤ ‖gap V U‖ := by
    refine hq.trans (((adjoint (gap V U)).opNorm_comp_le _).trans ?_)
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) h.le
  let R := LinearIsometryEquiv.ofSurjective Q (LinearMap.surjective_of_injective
    (f := Q.toLinearMap) Q.injective)
  refine ⟨R,hpos,hunique, ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)⟩
  let d := Q x - analysisMap V (U x)
  have he : V (Q x) - U x = V d - residual V (U x) := by
    unfold d
    rw [map_sub]
    change _ = _ - (U x - V (analysisMap V (U x)))
    abel
  have hd : ‖d‖ ≤ ‖gap V U‖ * ‖x‖ := ((synth Q - overlap V U).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  change ‖V (Q x) - U x‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [he, norm_sub_rev, norm_sub_sq_real, residual_orthogonal, V.norm_map,
    mul_zero, sub_zero, mul_assoc, mul_pow, Real.sq_sqrt (by norm_num), two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((gap V U).le_opNorm x) 2)
    (pow_le_pow_left₀ (norm_nonneg _) hd 2)

end AHT.Spectral
