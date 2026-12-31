import AHT.Power.MeasurableMatrixRoot

/-!
# Observable projectors and the selected span

The full-column-rank formula is extended by zero on rank loss. On the
regular branch the augmented projector can be evaluated without choosing
the coordinates of the empirical singular vectors.
-/

namespace AHT.Power.MatrixOps
noncomputable section
open MeasureTheory ContinuousLinearMap Spectral
open scoped RealInnerProductSpace

variable {E F R Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]

theorem gram_injective_iff (A : E →L[ℝ] F) :
    Function.Injective ((adjoint A).comp A) ↔ Function.Injective A :=
  A.adjoint_comp_self_injective_iff

theorem measurable_full_rank {A : Ω → E →L[ℝ] F} (hA : Measurable A) :
    MeasurableSet {z | Function.Injective (A z)} := by
  simpa only [gram_injective_iff] using
    measurable_injective (measurable_comp (measurable_adjoint hA) hA)

def rangeProj (A : E →L[ℝ] F) :=
  A.comp ((Ring.inverse ((adjoint A).comp A)).comp (adjoint A))

theorem measurable_rangeProj {A : Ω → E →L[ℝ] F} (hA : Measurable A) :
    Measurable fun z => rangeProj (A z) :=
  measurable_comp hA (measurable_comp
    (measurable_inverse (measurable_comp (measurable_adjoint hA) hA)) (measurable_adjoint hA))

theorem rangeProj_zero {A : E →L[ℝ] F} (h : ¬ Function.Injective A) : rangeProj A = 0 := by
  rw [rangeProj,inverse_zero (mt (gram_injective_iff A).mp h)]
  ext x
  simp

theorem rangeProj_eq {A : E →L[ℝ] F} (h : Function.Injective A) :
    rangeProj A = (LinearMap.range A.toLinearMap).starProjection := by
  ext x
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · exact ⟨(Ring.inverse ((adjoint A).comp A)) (adjoint A x),rfl⟩
  · rintro _ ⟨v,rfl⟩
    change ⟪x - rangeProj A x,A v⟫ = 0
    rw [← adjoint_inner_left,map_sub,rangeProj,comp_apply,comp_apply]
    have he := apply_inverse ((gram_injective_iff A).mpr h) (adjoint A x)
    rw [comp_apply] at he
    rw [he,sub_self,inner_zero_left]

theorem rangeProj_eq_projector {A : E →L[ℝ] F} {U : E →ₗᵢ[ℝ] F}
    (h : Function.Injective A) (hu : Set.range A = Set.range U) :
    rangeProj A = projector U := by
  rw [rangeProj_eq h]
  ext x
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact hu.ge ⟨analysisMap U x,rfl⟩
  · intro y hy
    rw [inner_sub_left,inner_proj_mem U x (hu.le hy),sub_self]

theorem rangeProj_synth (U : E →ₗᵢ[ℝ] F) : rangeProj (synth U) = projector U :=
  rangeProj_eq_projector U.injective rfl

/-- On the regular branch, T spans the empirical guided subspace, and B
lists the orthonormal retained columns. -/
def augmentedProj (T : E →L[ℝ] F) (B : R →L[ℝ] F) :=
  rangeProj B + (rangeProj T - rangeProj ((rangeProj T).comp B))

theorem measurable_augmentedProj {T : Ω → E →L[ℝ] F} {B : Ω → R →L[ℝ] F}
    (hT : Measurable T) (hB : Measurable B) :
    Measurable fun z => augmentedProj (T z) (B z) :=
  (measurable_rangeProj hB).add ((measurable_rangeProj hT).sub
    (measurable_rangeProj (measurable_comp (measurable_rangeProj hT) hB)))

theorem augmentedProj_eq {T : E →L[ℝ] F} {V A : E →ₗᵢ[ℝ] F} {B : R →ₗᵢ[ℝ] F}
    (hi : Function.Injective T) (hv : Set.range T ⊆ Set.range V)
    (hg : Function.Injective ((rangeProj T).comp (synth B))) (ha : Selected V B A) :
    augmentedProj T (synth B) = projector A := by
  have ht := rangeProj_eq_projector hi (full_range hi hv)
  rw [ht] at hg
  have hg' : Function.Injective (guided V B) := hg
  obtain ⟨W,_,_,_,_,_,hw⟩ := polar hg'
  rw [augmentedProj,rangeProj_synth,ht,(ha.exhaust hg').projector_eq hw]
  exact congrArg (fun P => projector B + (projector V - P)) (rangeProj_eq_projector hg' hw)

end
end AHT.Power.MatrixOps
