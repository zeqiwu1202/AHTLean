import AHT.Geometry.Selection

/-! The Frobenius criterion has maximum J. Equality is equivalent to
the range condition used in the perturbation argument, including ties. -/
noncomputable section
open ContinuousLinearMap Module
open scoped RealInnerProductSpace
namespace AHT.Spectral
variable {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]

def frobSq (T : E →L[ℝ] F) := ∑ i, ‖T (stdOrthonormalBasis ℝ E i)‖^2

theorem frob_adjoint (T : E →L[ℝ] F) : frobSq (adjoint T) = frobSq T := by
  unfold frobSq
  simp_rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_right (adjoint T _),
    adjoint_inner_right]
  rw [Finset.sum_comm]
  simp_rw [(stdOrthonormalBasis ℝ F).sum_sq_inner_left]

omit [FiniteDimensional ℝ F] in
theorem frobSq_nonneg (T : E →L[ℝ] F) : 0 ≤ frobSq T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℝ F] in
theorem frobSq_zero (T : E →L[ℝ] F) : frobSq T = 0 ↔ ∀ x, T x = 0 := by
  constructor
  · intro h x
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
    rw [← (stdOrthonormalBasis ℝ E).sum_repr x,map_sum]
    exact Finset.sum_eq_zero (fun i hi => by
      have hi' := hz i hi
      rw [sq_eq_zero_iff,norm_eq_zero] at hi'
      rw [map_smul,hi',smul_zero])
  · intro h
    simp [frobSq,h]

variable (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (A : E →ₗᵢ[ℝ] F)
def structuralPart := (analysisMap A).comp ((residual B).comp (synth V))
def retainedPart := (analysisMap A).comp (synth B)
def criterion := frobSq (structuralPart V B A) + frobSq (retainedPart B A)
def lost := (residual V).comp ((residual B).comp (synth A))

theorem criterion_split :
    criterion V B A + frobSq (lost V B A) = finrank ℝ E := by
  rw [criterion,← frob_adjoint (structuralPart V B A),← frob_adjoint (retainedPart B A)]
  simp only [structuralPart,retainedPart,analysisMap,adjoint_comp,adjoint_residual,
    adjoint_adjoint,frobSq,← Finset.sum_add_distrib]
  have he (x : E) :
      ‖analysisMap V (residual B (A x))‖^2 + ‖analysisMap B (A x)‖^2 +
      ‖lost V B A x‖^2 = ‖x‖^2 := by
    change _ + ‖residual V (residual B (A x))‖^2 = _
    rw [← A.norm_map x]
    linarith [split_norm B (A x),split_norm V (residual B (A x))]
  calc
    _ = ∑ i, ‖stdOrthonormalBasis ℝ E i‖^2 := Finset.sum_congr rfl fun i _ => he _
    _ = _ := by simp [OrthonormalBasis.norm_eq_one]

theorem criterion_le : criterion V B A ≤ finrank ℝ E := by
  linarith [criterion_split V B A, frobSq_nonneg (lost V B A)]

theorem lost_zero : (∀ x, lost V B A x = 0) ↔ Selected V B A := by
  constructor
  · intro h x
    have hv : residual B (A x) = V (analysisMap V (residual B (A x))) :=
      sub_eq_zero.mp (h x)
    refine ⟨analysisMap B (A x),analysisMap V (residual B (A x)),?_,?_⟩
    · rw [← hv]
      exact (analysis_zero B _).mpr (residual_orthogonal B _)
    · rw [← hv]
      change A x = _ + (A x - B (analysisMap B (A x)))
      abel
  · intro h x
    obtain ⟨u,v,hv,hx⟩ := h x
    have hf : residual B (V v) = V v := by
      change V v - B (analysisMap B (V v)) = _
      rw [hv,map_zero,sub_zero]
    change residual V (residual B (A x)) = _
    rw [hx,map_add,residual_synth,zero_add,hf,residual_synth]

theorem criterion_eq : criterion V B A = finrank ℝ E ↔ Selected V B A := by
  rw [← lost_zero,← frobSq_zero]
  constructor <;> intro h <;> linarith [criterion_split V B A]

theorem Selected.maximal {V : E →ₗᵢ[ℝ] F} {B : R →ₗᵢ[ℝ] F} {A : E →ₗᵢ[ℝ] F}
    (h : Selected V B A) (A' : E →ₗᵢ[ℝ] F) : criterion V B A' ≤ criterion V B A :=
  (criterion_le V B A').trans_eq ((criterion_eq V B A).mpr h).symm

end AHT.Spectral
