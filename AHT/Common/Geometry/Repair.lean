import AHT.Common.Geometry.Blend

/-! A single finite-rank perturbation and one mixing probability work for
every block size and every original design. -/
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

omit [CompleteSpace H] in
theorem block_pairs (x : E →ₗᵢ[ℝ] H) (b : E →ₗᵢ[ℝ] L) (T : H →L[ℝ] L) {c : ℝ}
    (h : c ≤ minStretch (compress x b T)) :
    Pairs T (LinearMap.range x.toLinearMap) (LinearMap.range b.toLinearMap) c := by
  rintro _ ⟨y,rfl⟩
  change c * ‖x y‖ ≤ ‖(LinearMap.range b.toLinearMap).starProjection (T (x y))‖
  have he : (LinearMap.range b.toLinearMap).starProjection (T (x y)) =
      b (analysisMap b (T (x y))) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ⟨_,rfl⟩
      ((Submodule.mem_orthogonal _ _).mpr ?_)
    rintro _ ⟨v,rfl⟩
    rw [real_inner_comm]
    exact residual_orthogonal b _ v
  rw [he,b.norm_map,x.norm_map]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (minStretch_le _ y)

structure Robust (A : H →L[ℝ] L) (c C : ℝ) (B : H →L[ℝ] L) : Prop where
  pos : 0 < c
  norm : ‖B‖ ≤ 1
  near : ‖B-A‖ ≤ C-c

variable {A B T : H →L[ℝ] L} {c C : ℝ}

omit [CompleteSpace H] [CompleteSpace L] in
theorem Robust.pairs (r : Robust A c C B) {U : Submodule ℝ H}
    {W : Submodule ℝ L} [W.HasOrthogonalProjection] (h : Pairs A U W C) :
    Pairs B U W c :=
  h.weaken r.near

theorem Robust.reverse (r : Robust A c C B) {U : Submodule ℝ H}
    {W : Submodule ℝ L} [U.HasOrthogonalProjection] (h : Pairs (adjoint A) W U C) :
    Pairs (adjoint B) W U c :=
  h.weaken (by rw [← map_sub,adjoint.norm_map]; exact r.near)

omit [CompleteSpace H] in
theorem robust_repair {ι : Type} (s : Finset ι)
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    [∀ i, FiniteDimensional ℝ (G i)] [∀ i, Nontrivial (G i)]
    (x : ∀ i, G i →ₗᵢ[ℝ] H) (b : ∀ i, G i →ₗᵢ[ℝ] L)
    (ha : ‖A‖ ≤ 1) (ht : ‖T‖ ≤ 1)
    (hi : ∀ i ∈ s, Function.Injective (compress (x i) (b i) T)) (hC : 0 < C) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ ω ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ S : H →L[ℝ] L, ‖S‖ ≤ 1 →
        let R := blend ω (blend t A T) S
        Robust A c C R ∧ ∀ i ∈ s, c ≤ minStretch (compress (x i) (b i) R) := by
  obtain ⟨t,⟨hp,he⟩,h⟩ := repair (s : Set ι) s.finite_toSet
    (fun i => compress (x i) (b i) A) (fun i => compress (x i) (b i) T) hi
    (show 0 < C/4 by positivity)
  obtain ⟨hq,ht'⟩ := lt_min_iff.mp he
  let B := blend t A T
  have hn : ‖B‖ ≤ 1 := blend_contraction ha ht ⟨hp.le,hq.le⟩
  let f := fun i => minStretch (compress (x i) (b i) B)
  have hf (i) (his : i ∈ s) : 0 < f i := by
    unfold f B
    rw [compress_blend]
    exact minStretch_pos _ (h i his)
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ f i := by
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hl⟩ := s.exists_min_image f hs
      exact ⟨f i,hf i hi,hl⟩
    · exact ⟨1,one_pos,fun i hi => (hs ⟨i,hi⟩).elim⟩
  let c := min (C/4) (d/2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  obtain ⟨ω,hω,hω'⟩ := exists_between (lt_min one_pos (half_pos hc))
  obtain ⟨ho,ho'⟩ := lt_min_iff.mp hω'
  refine ⟨t,⟨hp,hq⟩,ω,⟨hω,ho⟩,c,hc,fun S hs => ?_⟩
  have hdist := blend_dist hn hs hω.le
  refine ⟨⟨hc,blend_contraction hn hs ⟨hω.le,ho.le⟩,?_⟩,fun i hi => ?_⟩
  · apply (norm_sub_le_norm_sub_add_norm_sub _ B _).trans
    have hBA : ‖B - A‖ ≤ 2*t := blend_dist ha ht hp.le
    exact (add_le_add hdist hBA).trans (by linarith [show c ≤ C/4 from min_le_left _ _])
  · rw [norm_sub_rev] at hdist
    have hj := (hd' i hi).trans (compress_perturb (x i) (b i) B (blend ω B S))
    change c ≤ minStretch (compress (x i) (b i) (blend ω B S))
    linarith [show c ≤ d/2 from min_le_right _ _]

end AHT.Common.Geometry
