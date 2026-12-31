import AHT.Common.Geometry.Invariant
import AHT.Common.Geometry.Repair

/-! The two inequalities in (brs-geometry) in operator coordinates. -/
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

variable {x : E →ₗᵢ[ℝ] H} {b : F →ₗᵢ[ℝ] L} {B : R →ₗᵢ[ℝ] F}
    {T A : H →L[ℝ] L} {c C l u : ℝ} {d : Damping H}

structure Bounds (x : E →ₗᵢ[ℝ] H) (b : F →ₗᵢ[ℝ] L) (B : R →ₗᵢ[ℝ] F)
    (T : H →L[ℝ] L) (c l u : ℝ) : Prop where
  lower : c*l ≤ minStretch (compress x b T)
  upper : minStretch (compress x b T) ≤ u
  guided : ∀ V : E →ₗᵢ[ℝ] F, Set.range (compress x b T) ⊆ Set.range V →
    c ≤ minStretch ((analysisMap V).comp (synth B))

variable [Nontrivial E] [Nontrivial R]

theorem large_blocks (r : Robust A c C T)
    {Xp Xm : Submodule ℝ H} {Wm Wp : Submodule ℝ L}
    [FiniteDimensional ℝ Xp] [FiniteDimensional ℝ Xm] [Wm.HasOrthogonalProjection]
    (h : Pairs A Xp Wm C) (h' : Pairs (adjoint A) Wp Xm C)
    (xp : ∀ y, x y ∈ Xp) (xm : (Xm : Set H) ⊆ Set.range x)
    (wm : (Wm : Set L) ⊆ Set.range b) (wp : ∀ v, b (B v) ∈ Wp)
    (hp : ∀ y ∈ Xp, ∀ i, ⟪d.φ i,y⟫ ≠ 0 → d.φ i ∈ Xp)
    (hm : ∀ y ∈ Xm, ∀ i, ⟪d.φ i,y⟫ ≠ 0 → d.φ i ∈ Xm)
    (hl : l ∈ Set.Icc (0:ℝ) 1) (hd : ∀ y, ∀ i, ⟪d.φ i,x y⟫ ≠ 0 → l ≤ d.r i)
    (hu : ∃ y : E, ‖y‖ = 1 ∧ ‖d.op (x y)‖ ≤ u) :
    Bounds x b B (T.comp d.op) c l u := by
  refine ⟨compress_lower r.pos.le (r.pairs h) (fun y => d.maps (xp y) (hp _ (xp y))) wm
      (fun y => d.norm_ge (x y) hl.2 hl.1 (hd y)),compress_upper r.norm hu,
    fun V hv => guided_lower r.norm (r.reverse h') ?_ wp hv⟩
  intro g hg
  obtain ⟨z,hz,he⟩ := d.onto hm g hg
  obtain ⟨y,rfl⟩ := xm hz
  exact ⟨y,he⟩

theorem small_blocks (r : Robust A c C T) {b' : E →ₗᵢ[ℝ] L}
    (h : c ≤ minStretch (compress x b' T))
    (wm : Set.range b' ⊆ Set.range b) (wp : ∀ v, b (B v) ∈ Set.range b')
    (hf : ∀ y, d.op (x y) = x y)
    (hl : l ≤ 1) (hu : 1 ≤ u) :
    Bounds x b B (T.comp d.op) c l u := by
  have ha : c ≤ minStretch (compress b' x (adjoint T)) := by
    rwa [← compress_adjoint,minStretch_adjoint]
  obtain ⟨z,hz,_⟩ := minStretch_attained (compress x b' T)
  refine ⟨compress_lower r.pos.le (block_pairs x b' T h)
      (fun y => ⟨y,(hf y).symm⟩) wm (fun y => ?_),compress_upper r.norm ⟨z,hz,?_⟩,
    fun V hv => guided_lower r.norm (block_pairs b' x _ ha) ?_ wp hv⟩
  · rw [hf]
    exact mul_le_of_le_one_left (norm_nonneg _) hl
  · rwa [hf,x.norm_map,hz]
  · rintro _ ⟨y,rfl⟩
    exact ⟨y,hf y⟩

omit [Nontrivial R] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem witness (h : ∃ i, d.φ i ∈ Set.range x ∧ d.r i ≤ u) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖d.op (x y)‖ ≤ u := by
  obtain ⟨i,⟨y,hy⟩,hi⟩ := h
  refine ⟨y,by rw [← x.norm_map y,hy,d.orth.norm_eq_one],?_⟩
  rwa [hy,d.eigen,norm_smul,d.orth.norm_eq_one,mul_one,Real.norm_of_nonneg (d.pos i).le]

end AHT.Common.Geometry
