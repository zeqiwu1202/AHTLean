import AHT.Geometry.Rotate

/-! Span of the selected instruments. A J-frame made from retained
vectors and guided vectors orthogonal to them exhausts their sum when
the projected retained frame is injective. No simplicity of singular values. -/
noncomputable section
open ContinuousLinearMap
namespace AHT.Spectral
variable {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [CompleteSpace F] [FiniteDimensional ℝ R]

def Selected (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (A : E →ₗᵢ[ℝ] F) : Prop :=
  ∀ x : E, ∃ u v, analysisMap B (V v) = 0 ∧ A x = B u + V v

variable {V A : E →ₗᵢ[ℝ] F} {B : R →ₗᵢ[ℝ] F}

omit [FiniteDimensional ℝ E] in
theorem Selected.rotate (h : Selected V B A) (U : F ≃ₗᵢ[ℝ] F) (W : R ≃ₗᵢ[ℝ] R) :
    Selected (pull U V) (changeBasis U B W) (pull U A) := by
  intro x
  obtain ⟨u,v,hv,hx⟩ := h x
  refine ⟨W.symm u,v,(rotated_kernel U W B _).mpr hv,?_⟩
  change U.symm (A x) = U.symm (B (W (W.symm u))) + U.symm (V v)
  rw [hx,map_add,W.apply_symm_apply]

theorem guided_unique (hi : Function.Injective (guided V B)) {u : R} {v : E}
    (h : analysisMap B (V v) = 0) (he : analysisMap V (B u + V v) = 0) :
    B u + V v = 0 := by
  have hv : V v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have ht := (analysis_zero V _).mp he v
    rw [inner_add_left,real_inner_comm (V v) (B u), (analysis_zero B _).mp h,zero_add] at ht
    exact ht
  rw [hv,add_zero] at he ⊢
  have hu : u = 0 := hi (by
    rw [map_zero]; change V (analysisMap V (B u)) = 0; rw [he,map_zero])
  rw [hu,map_zero]

theorem Selected.exhaust (h : Selected V B A) (hi : Function.Injective (guided V B)) :
    Augmented V B A := by
  have inj : Function.Injective ((analysisMap V).comp (synth A)) := by
    intro x y he
    have hz : analysisMap V (A (x-y)) = 0 := by rw [map_sub,map_sub]; exact sub_eq_zero.mpr he
    obtain ⟨u,v,hv,he'⟩ := h (x-y)
    rw [he'] at hz
    exact sub_eq_zero.mp (A.injective (he'.trans ((guided_unique hi hv hz).trans
      (map_zero A).symm)))
  have surj : Function.Surjective ((analysisMap V).comp (synth A)) :=
    LinearMap.surjective_of_injective (f := ((analysisMap V).comp (synth A)).toLinearMap) inj
  intro z
  constructor
  · rintro ⟨x,rfl⟩; exact h x
  · rintro ⟨u,v,hv,rfl⟩
    obtain ⟨x,hx⟩ := surj (analysisMap V (B u + V v))
    obtain ⟨a,w,hw,he⟩ := h x
    have hd : B (a-u) + V (w-v) = A x - (B u + V v) := by rw [map_sub,map_sub,he]; abel
    have hz : analysisMap V (B (a-u) + V (w-v)) = 0 := by
      rw [hd,map_sub]; exact sub_eq_zero.mpr hx
    exact ⟨x,sub_eq_zero.mp (hd.symm.trans (guided_unique hi
      (by rw [map_sub,map_sub,hw,hv,sub_zero]) hz))⟩

theorem full_range {S : E →L[ℝ] F} (hi : Function.Injective S)
    (h : Set.range S ⊆ Set.range V) : Set.range S = Set.range V := by
  have inj : Function.Injective ((analysisMap V).comp S) := by
    intro x y he
    apply hi
    rw [← range_fixed h x, ← range_fixed h y]
    exact congrArg V he
  have hs : Function.Surjective ((analysisMap V).comp S) :=
    LinearMap.surjective_of_injective (f := ((analysisMap V).comp S).toLinearMap) inj
  refine Set.Subset.antisymm h ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hs x
  exact ⟨y, (range_fixed h y).symm.trans (congrArg V hy)⟩

end AHT.Spectral
