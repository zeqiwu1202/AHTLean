import AHT.Geometry.Selection

/-! The two projections used in the common-class geometry. -/
noncomputable section
open ContinuousLinearMap Module AHT.Spectral
open scoped RealInnerProductSpace
namespace AHT.Common.Geometry
variable {H L E F R : Type*} [NormedAddCommGroup H] [NormedAddCommGroup L]
    [InnerProductSpace ℝ H] [InnerProductSpace ℝ L]
    [CompleteSpace H] [CompleteSpace L]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]

variable {U : Submodule ℝ H} {W : Submodule ℝ L}
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] {c : ℝ}

omit [CompleteSpace H] in
theorem projection_le {x : H} (hc : 0 ≤ c)
    (h : ∀ u ∈ U, |⟪x,u⟫| ≤ c * ‖u‖) : ‖U.starProjection x‖ ≤ c := by
  by_cases hx : U.starProjection x = 0
  · rwa [hx,norm_zero]
  have he : ⟪x,U.starProjection x⟫ = ‖U.starProjection x‖^2 := by
    rw [real_inner_comm]
    exact U.re_inner_starProjection_eq_normSq x
  have hh := h _ (U.starProjection_apply_mem x)
  rw [he,abs_of_nonneg (sq_nonneg _),sq] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx)

theorem in_frame (b : E →ₗᵢ[ℝ] H) (x u : H) (hu : u ∈ Set.range b) :
    |⟪x,u⟫| ≤ ‖analysisMap b x‖ * ‖u‖ := by
  rw [← inner_proj_mem b x hu]
  exact (abs_real_inner_le_norm _ _).trans_eq (by
    change ‖b (analysisMap b x)‖ * _ = _
    rw [b.norm_map])

theorem coefficient_le (b : E →ₗᵢ[ℝ] H) (x : H) :
    ‖analysisMap b x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by linarith [split_norm b x,sq_nonneg ‖residual b x‖]) (norm_nonneg _)

omit [FiniteDimensional ℝ F] in
omit [CompleteSpace H] [CompleteSpace L] in
theorem contraction {T : H →L[ℝ] L} (ht : ‖T‖ ≤ 1) (x : H) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

def Pairs (T : H →L[ℝ] L) (U : Submodule ℝ H) (W : Submodule ℝ L)
    [W.HasOrthogonalProjection] (c : ℝ) : Prop :=
  ∀ x ∈ U, c * ‖x‖ ≤ ‖W.starProjection (T x)‖

variable {T S : H →L[ℝ] L} {c' : ℝ}

omit [CompleteSpace H] [CompleteSpace L] [U.HasOrthogonalProjection] in
theorem Pairs.weaken (h : Pairs T U W c) (he : ‖S-T‖ ≤ c-c') :
    Pairs S U W c' := by
  intro x hx
  have hb := (W.norm_starProjection_apply_le ((S-T) x)).trans
    (((S-T).le_opNorm x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
  rw [sub_apply,map_sub,norm_sub_rev] at hb
  linarith [norm_sub_norm_le (W.starProjection (T x)) (W.starProjection (S x)),h x hx]

omit [CompleteSpace H] [U.HasOrthogonalProjection] in
theorem Pairs.forward (h : Pairs T U W c) (b : F →ₗᵢ[ℝ] L)
    (hw : (W : Set L) ⊆ Set.range b) {x : H} (hx : x ∈ U) :
    c * ‖x‖ ≤ ‖analysisMap b (T x)‖ :=
  (h _ hx).trans (projection_le (norm_nonneg _) fun u hu => in_frame b _ u (hw hu))

omit [W.HasOrthogonalProjection] in
theorem Pairs.reverse {V : E →ₗᵢ[ℝ] F} {b : F →ₗᵢ[ℝ] L} (h : Pairs (adjoint T) W U c)
    (ht : ‖T‖ ≤ 1) (hr : ∀ x ∈ U, analysisMap b (T x) ∈ Set.range V)
    (v : F) (hv : b v ∈ W) : c * ‖v‖ ≤ ‖analysisMap V v‖ := by
  have he := h _ hv
  rw [b.norm_map] at he
  refine he.trans (projection_le (norm_nonneg _) ?_)
  intro x hx
  rw [adjoint_inner_left]
  change |⟪synth b v,T x⟫| ≤ _
  rw [← adjoint_inner_right]
  exact (in_frame V v _ (hr x hx)).trans (mul_le_mul_of_nonneg_left
    ((coefficient_le b _).trans (contraction ht x)) (norm_nonneg _))

end AHT.Common.Geometry
