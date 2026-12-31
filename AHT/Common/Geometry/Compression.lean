import AHT.Common.Geometry.Projection

/-! Guided singular values for the compressed conditional mean operator,
including partial weight levels at both sieve cutoffs. -/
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

def compress (x : E →ₗᵢ[ℝ] H) (b : F →ₗᵢ[ℝ] L) (T : H →L[ℝ] L) :=
  (analysisMap b).comp (T.comp (synth x))

variable {x : E →ₗᵢ[ℝ] H} {b : F →ₗᵢ[ℝ] L} {T : H →L[ℝ] L} {D : H →L[ℝ] H}
    {B : R →ₗᵢ[ℝ] F} {V : E →ₗᵢ[ℝ] F} {c l u : ℝ}

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
theorem compress_upper (ht : ‖T‖ ≤ 1)
    (hu : ∃ y : E, ‖y‖ = 1 ∧ ‖D (x y)‖ ≤ u) :
    minStretch (compress x b (T.comp D)) ≤ u := by
  obtain ⟨y,hy,hu⟩ := hu
  exact (minStretch_unit _ hy).trans ((coefficient_le b _).trans ((contraction ht _).trans hu))

omit [CompleteSpace H] in
theorem compress_lower [Nontrivial E] {U : Submodule ℝ H} {W : Submodule ℝ L}
    [W.HasOrthogonalProjection] (hc : 0 ≤ c) (h : Pairs T U W c)
    (hU : ∀ y, D (x y) ∈ U) (hW : (W : Set L) ⊆ Set.range b)
    (hd : ∀ y, l * ‖x y‖ ≤ ‖D (x y)‖) :
    c*l ≤ minStretch (compress x b (T.comp D)) := by
  obtain ⟨y,hy,he⟩ := minStretch_attained (compress x b (T.comp D))
  have hl := hd y
  rw [x.norm_map,hy,mul_one] at hl
  exact (mul_le_mul_of_nonneg_left hl hc).trans ((h.forward b hW (hU y)).trans_eq he.symm)

theorem guided_lower [Nontrivial R] {U : Submodule ℝ H} {W : Submodule ℝ L}
    [U.HasOrthogonalProjection] (ht : ‖T‖ ≤ 1) (h : Pairs (adjoint T) W U c)
    (hU : ∀ g ∈ U, ∃ y, D (x y) = g) (hW : ∀ v, b (B v) ∈ W)
    (hv : Set.range (compress x b (T.comp D)) ⊆ Set.range V) :
    c ≤ minStretch ((analysisMap V).comp (synth B)) := by
  have hr (g : H) (hg : g ∈ U) : analysisMap b (T g) ∈ Set.range V := by
    obtain ⟨y,rfl⟩ := hU g hg
    exact hv ⟨y,rfl⟩
  obtain ⟨v,hv',he⟩ := minStretch_attained ((analysisMap V).comp (synth B))
  have hl := h.reverse ht hr (B v) (hW v)
  rw [B.norm_map,hv',mul_one] at hl
  exact hl.trans_eq he.symm

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
theorem compress_contraction (x : E →ₗᵢ[ℝ] H) (b : F →ₗᵢ[ℝ] L) (T : H →L[ℝ] L) :
    ‖compress x b T‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  exact (coefficient_le b _).trans ((T.le_opNorm (x y)).trans_eq (by rw [x.norm_map]))

omit [CompleteSpace H] in
theorem compress_perturb [Nontrivial E] (x : E →ₗᵢ[ℝ] H) (b : F →ₗᵢ[ℝ] L)
    (T S : H →L[ℝ] L) : minStretch (compress x b T) ≤ minStretch (compress x b S) + ‖T-S‖ := by
  have he : compress x b T - compress x b S = compress x b (T-S) := by
    ext y
    simp only [compress,comp_apply,sub_apply,map_sub]
  have hs := minStretch_perturb (compress x b T) (compress x b S)
  rw [he] at hs
  exact hs.trans (add_le_add le_rfl (compress_contraction _ _ _))

theorem compress_adjoint (x : E →ₗᵢ[ℝ] H) (b : F →ₗᵢ[ℝ] L) (T : H →L[ℝ] L) :
    adjoint (compress x b T) = compress b x (adjoint T) := by
  unfold compress analysisMap
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint]
  rfl

end AHT.Common.Geometry
