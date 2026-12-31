import AHT.Geometry.Polar

/-! The augmented instrument span and its orthogonal projection.
Here V is the synthesis map of the guided frame, B is the retained frame.
The definition is invariant to the choices of orthonormal bases. -/
noncomputable section
open ContinuousLinearMap Real
namespace AHT.Spectral
variable {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [CompleteSpace F] [FiniteDimensional ℝ R]

def Augmented (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (A : E →ₗᵢ[ℝ] F) : Prop :=
  ∀ x, x ∈ Set.range A ↔ ∃ (u : R) (v : E), analysisMap B (V v) = 0 ∧ x = B u + V v

def guided (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) := (projector V).comp (synth B)

omit [FiniteDimensional ℝ R] in
theorem guided_min (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) :
    minStretch (guided V B) = minStretch ((analysisMap V).comp (synth B)) := by
  have he (x : R) : ‖guided V B x‖ = ‖(analysisMap V).comp (synth B) x‖ := V.norm_map _
  simp only [minStretch, he]

theorem inner_proj (U : E →ₗᵢ[ℝ] F) (x y : F) :
    inner ℝ (projector U x) y = inner ℝ x (projector U y) := by
  have ht : adjoint (projector U) = projector U := by
    unfold projector analysisMap; rw [adjoint_comp, adjoint_adjoint]
  exact ((congrArg (fun L : F →L[ℝ] F => inner ℝ (L x) y) ht).symm).trans
    (adjoint_inner_left (projector U) y x)

theorem inner_proj_mem (U : E →ₗᵢ[ℝ] F) (x : F) {y : F} (hy : y ∈ Set.range U) :
    inner ℝ (projector U x) y = inner ℝ x y := by
  obtain ⟨z,rfl⟩ := hy
  rw [inner_proj, projector_synth]

theorem analysis_zero (U : E →ₗᵢ[ℝ] F) (x : F) :
    analysisMap U x = 0 ↔ ∀ y, inner ℝ x (U y) = 0 := by
  have he (y : E) : inner ℝ x (U y) = inner ℝ (analysisMap U x) y :=
    (adjoint_inner_left (synth U) y x).symm
  simp only [he]
  exact ⟨fun h y => by rw [h,inner_zero_left],
    fun h => inner_self_eq_zero.mp (h _)⟩

theorem characterize_proj (U : E →ₗᵢ[ℝ] F) (x y : F) (hy : y ∈ Set.range U)
    (he : ∀ z ∈ Set.range U, inner ℝ y z = inner ℝ x z) : projector U x = y := by
  obtain ⟨w,rfl⟩ := hy
  have hh (z : E) : inner ℝ (analysisMap U x) z = inner ℝ w z := by
    rw [← U.inner_map_map w z, he _ (Set.mem_range_self z)]
    exact adjoint_inner_left (synth U) z x
  have ht : analysisMap U x = w := by
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sub_left, hh, sub_self]
  exact congrArg U ht

variable {V A : E →ₗᵢ[ℝ] F} {B W : R →ₗᵢ[ℝ] F}

omit [FiniteDimensional ℝ E] in
theorem Augmented.retains (ha : Augmented V B A) (z : R) : B z ∈ Set.range A := by
  exact (ha _).mpr ⟨z,0,by simp,by simp⟩

theorem Augmented.projector_eq (ha : Augmented V B A)
    (hw : Set.range (guided V B) = Set.range W) :
    projector A = projector B + (projector V - projector W) := by
  have inc (z : R) : W z ∈ Set.range V := by
    obtain ⟨v,hv⟩ := hw.ge (Set.mem_range_self z)
    exact ⟨analysisMap V (B v),hv⟩
  apply ContinuousLinearMap.ext
  intro x
  let t := projector V x - projector W x
  have ht : t ∈ Set.range V := by
    obtain ⟨v,hv⟩ := inc (analysisMap W x)
    refine ⟨analysisMap V x - v, ?_⟩
    rw [map_sub,hv]; rfl
  have ht0 : analysisMap B t = 0 := by
    apply (analysis_zero B t).mpr
    intro y
    have hy : projector V (B y) ∈ Set.range W := hw.le (Set.mem_range_self y)
    have he : projector V (projector W x) = projector W x := by
      obtain ⟨v,hv⟩ := inc (analysisMap W x)
      change projector V (W (analysisMap W x)) = W (analysisMap W x)
      rw [← hv, projector_synth]
    unfold t
    rw [inner_sub_left, inner_proj, ← inner_proj_mem W x hy, ← inner_proj V, he, sub_self]
  rw [add_apply, sub_apply]
  apply characterize_proj
  · obtain ⟨v,hv⟩ := ht
    exact (ha _).mpr ⟨analysisMap B x,v,by rw [hv, ht0],by rw [hv]; rfl⟩
  · intro z hz
    obtain ⟨u,v,hv,rfl⟩ := (ha _).mp hz
    have h1 : inner ℝ (projector W x) (V v) = 0 := by
      obtain ⟨w,hw'⟩ := hw.ge (Set.mem_range_self (analysisMap W x))
      change inner ℝ (W (analysisMap W x)) _ = _
      rw [← hw']
      change inner ℝ (projector V (B w)) (V v) = _
      rw [inner_proj, projector_synth, real_inner_comm, (analysis_zero B _).mp hv]
    have h2 : inner ℝ (projector B x) (V v) = 0 := by
      rw [inner_proj]; change inner ℝ x (B (analysisMap B (V v))) = _
      rw [hv, map_zero, inner_zero_right]
    change inner ℝ (projector B x + t) _ = _
    rw [inner_add_right, inner_add_left, inner_add_left, inner_proj_mem B x (Set.mem_range_self u),
      (analysis_zero B t).mp ht0, h2, inner_add_right]
    unfold t
    rw [inner_sub_left, h1, inner_proj, projector_synth]
    abel

end AHT.Spectral
