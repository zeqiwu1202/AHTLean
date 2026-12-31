import AHT.Size.Bessel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Trace identities and population projections with orthonormal rows -/

open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Projected

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design H X W Z} {P : Measure Z} [IsProbabilityMeasure P]
  {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Operator

variable [CompleteSpace V] [CompleteSpace F]

theorem opNorm_le (A : V →L[ℝ] F) (ha : A.comp (adjoint A) = ContinuousLinearMap.id ℝ F) :
    ‖A‖ ≤ 1 := by
  have h := norm_adjoint_comp_self (adjoint A)
  rw [adjoint_adjoint, ha, adjoint.norm_map] at h
  nlinarith [norm_id_le (𝕜 := ℝ) (E := F)]

theorem gram_bound (A B : V →L[ℝ] F) :
    ‖(adjoint B).comp B - (adjoint A).comp A‖ ≤ (‖B‖ + ‖A‖) * ‖B - A‖ := by
  have h : (adjoint B).comp B - (adjoint A).comp A =
      (adjoint B).comp (B - A) + (adjoint (B - A)).comp A := by
    rw [map_sub, comp_sub, sub_comp]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)).trans ?_)
  rw [adjoint.norm_map, adjoint.norm_map, add_mul, mul_comm ‖A‖]

end Operator

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {z : W → V} {G K : ℝ}

/-- Whitened basis with identity second moment has trace equal to its dimension. -/
theorem from_isotropic [FiniteDimensional ℝ V] (hm : Measurable z) (hb : ∀ w, ‖z w‖ ≤ G)
    (hi : ∀ u v, (∫ ω, ⟪u,z (D.w ω)⟫ * ⟪v,z (D.w ω)⟫ ∂P) = ⟪u,v⟫) :
    Projected D P z G (Module.finrank ℝ V) := by
  let b := stdOrthonormalBasis ℝ V
  have p : Projected D P z G (∫ ω, ‖z (D.w ω)‖ ^ 2 ∂P) := ⟨hm, hb, hi, rfl⟩
  refine ⟨hm, hb, hi, ?_⟩
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => (p.direction_sq (b i)).integrable_sq)]
  simp [p.direction_sq_eq, b.orthonormal.norm_eq_one]

omit [SecondCountableTopology V] in
/-- Population projection z ↦ A z with A A' = I. -/
theorem project [CompleteSpace V] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [FiniteDimensional ℝ F] (p : Projected D P z G K)
    (A : V →L[ℝ] F) (ha : A.comp (adjoint A) = ContinuousLinearMap.id ℝ F) :
    Projected D P (A ∘ z) G (Module.finrank ℝ F) := by
  refine from_isotropic (A.continuous.measurable.comp p.meas) ?_ ?_
  · intro w
    exact (A.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_le A ha)).trans (p.bounded _))
  · intro u v
    simp only [Function.comp_apply, ← adjoint_inner_left A, p.isotropic]
    rw [adjoint_inner_right, ← comp_apply, ha, id_apply]

end AHT.Size.Projected
