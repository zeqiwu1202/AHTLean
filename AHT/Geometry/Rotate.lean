import AHT.Geometry.Stability

/-! Orthogonal changes of coordinates and the retained null space. -/
noncomputable section
open ContinuousLinearMap
namespace AHT.Spectral
variable {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]

abbrev rot (U : E ≃ₗᵢ[ℝ] E) := U.toContinuousLinearEquiv.toContinuousLinearMap

def pull (U : F ≃ₗᵢ[ℝ] F) (V : E →ₗᵢ[ℝ] F) :=
  U.symm.toLinearIsometry.comp V
def changeBasis (U : F ≃ₗᵢ[ℝ] F) (V : E →ₗᵢ[ℝ] F) (W : E ≃ₗᵢ[ℝ] E) :=
  (pull U V).comp W.toLinearIsometry
def rotate (U : F ≃ₗᵢ[ℝ] F) (A : E →L[ℝ] F) (W : E ≃ₗᵢ[ℝ] E) :=
  (rot U.symm).comp (A.comp (rot W))

theorem rot_bound (U : E ≃ₗᵢ[ℝ] E) : ‖rot U‖ ≤ 1 := synth_bound U.toLinearIsometry

theorem rotated_range (U : F ≃ₗᵢ[ℝ] F) (W : E ≃ₗᵢ[ℝ] E)
    {A : E →L[ℝ] F} {V : E →ₗᵢ[ℝ] F} (h : Set.range A = Set.range V) :
    Set.range (rotate U A W) = Set.range (pull U V) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := h.le (Set.mem_range_self (W x))
    exact ⟨y,congrArg U.symm hy⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := h.ge (Set.mem_range_self y)
    refine ⟨W.symm x, ?_⟩
    change U.symm (A (W (W.symm x))) = U.symm (V y)
    rw [W.apply_symm_apply,hx]

theorem rotated_min (U : F ≃ₗᵢ[ℝ] F) (A : E →L[ℝ] F) (W : E ≃ₗᵢ[ℝ] E) :
    minStretch (rotate U A W) = minStretch A := by
  unfold minStretch
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨W x, by simpa [Metric.mem_sphere] using hx, ?_⟩
    exact (U.symm.norm_map (A (W x))).symm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨W.symm x, by simpa [Metric.mem_sphere] using hx, ?_⟩
    change ‖U.symm (A (W (W.symm x)))‖ = _
    rw [U.symm.norm_map,W.apply_symm_apply]

variable [FiniteDimensional ℝ E] [CompleteSpace F] [FiniteDimensional ℝ R]

theorem adjoint_rot (U : E ≃ₗᵢ[ℝ] E) : adjoint (rot U) = rot U.symm := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := U.surjective x
  exact (analysis_synth U.toLinearIsometry y).trans (U.symm_apply_apply y).symm

omit [FiniteDimensional ℝ E] in
theorem rotated_kernel (U : F ≃ₗᵢ[ℝ] F) (W : R ≃ₗᵢ[ℝ] R) (B : R →ₗᵢ[ℝ] F)
    (x : F) :
    analysisMap (changeBasis U B W) (U.symm x) = 0 ↔ analysisMap B x = 0 := by
  rw [analysis_zero, analysis_zero]
  change (∀ y, inner ℝ (U.symm x) (U.symm (B (W y))) = 0) ↔ _
  simp only [LinearIsometryEquiv.inner_map_map]
  constructor
  · intro h y; obtain ⟨u,rfl⟩ := W.surjective y; exact h u
  · exact fun h y => h (W y)

omit [FiniteDimensional ℝ E] in
theorem Augmented.rotate {A V : E →ₗᵢ[ℝ] F} {B : R →ₗᵢ[ℝ] F}
    (h : Augmented V B A) (U : F ≃ₗᵢ[ℝ] F) (W : R ≃ₗᵢ[ℝ] R) :
    Augmented (pull U V) (changeBasis U B W) (pull U A) := by
  intro x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨u,v,hv,hz⟩ := (h (A z)).mp (Set.mem_range_self z)
    refine ⟨W.symm u, v, (rotated_kernel U W B _).mpr hv, ?_⟩
    change U.symm (A z) = U.symm (B (W (W.symm u))) + U.symm (V v)
    rw [hz, map_add, W.apply_symm_apply]
  · rintro ⟨u,v,hv,rfl⟩
    obtain ⟨z,hz⟩ := (h (B (W u) + V v)).mpr ⟨W u,v,(rotated_kernel U W B _).mp hv,rfl⟩
    exact ⟨z,(congrArg U.symm hz).trans (U.symm.map_add _ _)⟩

end AHT.Spectral
