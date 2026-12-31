import AHT.Geometry.Sphere
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Average change of the selected moments for a unit coefficient pair. -/
noncomputable section
open ContinuousLinearMap Module
open scoped RealInnerProductSpace
namespace AHT.Spectral
variable {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]
open MeasureTheory AHT.Covariance

theorem frob_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] F) : frobSq T = ∑ i, ‖T (b i)‖^2 := by
  rw [← frob_adjoint,frobSq]
  simp_rw [← b.sum_sq_inner_right (adjoint T _),adjoint_inner_right]
  rw [Finset.sum_comm]
  simp_rw [(stdOrthonormalBasis ℝ F).sum_sq_inner_left]

abbrev Coeff (E R : Type*) := WithLp 2 (E × R)
variable (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (A : E →ₗᵢ[ℝ] F)

def signal : Coeff E R →L[ℝ] E := LinearMap.toContinuousLinearMap
  (((structuralPart V B A).toLinearMap.coprod (retainedPart B A).toLinearMap).comp
    (WithLp.linearEquiv 2 ℝ (E × R)).toLinearMap)

theorem signal_apply (x : Coeff E R) :
    signal V B A x = structuralPart V B A x.fst + retainedPart B A x.snd := rfl

theorem frob_signal : frobSq (signal V B A) = criterion V B A := by
  rw [frob_basis ((stdOrthonormalBasis ℝ E).prod (stdOrthonormalBasis ℝ R)),
    Fintype.sum_sum_type]
  simp [OrthonormalBasis.prod_apply,signal_apply,criterion,frobSq]

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {Y : Z → F} {v : ℝ}

def drift (y : F) (x : Coeff E R) :=
  ⟪x.fst,analysisMap V (residual B y)⟫ + ⟪x.snd,analysisMap B y⟫

theorem signal_moment (h : White μ Y v) (x : Coeff E R) :
    (∫ z, drift V B (Y z) x • analysisMap A (Y z) ∂μ) = signal V B A x := by
  let u := residual B (V x.fst) + B x.snd
  have he (z : Z) : drift V B (Y z) x • analysisMap A (Y z) =
      analysisMap A (observation Y Y z u) := by
    rw [observation,InnerProductSpace.rankOne_apply,map_smul,real_inner_comm u (Y z)]
    unfold u
    rw [inner_add_left,← adjoint_inner_right (residual B),adjoint_residual]
    simp only [drift,analysisMap,adjoint_inner_right,synth,LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [he]
  rw [(analysisMap A).integral_comp_comm ((h.outer_int h).apply_continuousLinearMap u),
    ← ContinuousLinearMap.integral_apply (h.outer_int h)]
  change analysisMap A (cross μ Y Y u) = _
  rw [h.gram,one_apply,signal_apply]
  exact map_add (analysisMap A) _ _

variable [MeasurableSpace (Coeff E R)] [BorelSpace (Coeff E R)]
    {σ : Measure (Coeff E R)} [IsProbabilityMeasure σ]

theorem sphere_criterion (h : White μ Y v) (s : SphereLaw σ) :
    ((finrank ℝ E : ℝ) + finrank ℝ R) *
      (∫ x, ‖∫ z, drift V B (Y z) x • analysisMap A (Y z) ∂μ‖^2 ∂σ) =
        criterion V B A := by
  have he := (WithLp.linearEquiv 2 ℝ (E × R)).finrank_eq
  rw [finrank_prod] at he
  simp_rw [signal_moment V B A h]
  rw [← Nat.cast_add,← he,s.linear_average,frob_signal]

end AHT.Spectral
