import AHT.Size.ProjectedSample
import Mathlib.MeasureTheory.Function.L2Space

/-! # Bessel bound for a comparator in population coordinates -/

open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design H X W Z} {P : Measure Z} [IsProbabilityMeasure P]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] {z : W → V} {G J : ℝ}

def coefficient (D : Design H X W Z) (P : Measure Z) (z : W → V) (h : H) :=
  ∫ ω, D.score h ω • z (D.w ω) ∂P

namespace Projected

theorem direction_sq (p : Projected D P z G J) (u : V) :
    MemLp (fun ω => ⟪u,z (D.w ω)⟫) 2 P := by
  have hm := (p.direction u).mono D.info_le le_rfl
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine (integrable_const ((‖u‖ * G)^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact p.direction_bound u ω) 2

omit [IsProbabilityMeasure P] [BorelSpace V] [SecondCountableTopology V] in
theorem direction_sq_eq (p : Projected D P z G J) (u : V) :
    (∫ ω, ⟪u,z (D.w ω)⟫ ^ 2 ∂P) = ‖u‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_sq] using p.isotropic u u

theorem direction_norm (p : Projected D P z G J) (u : V) :
    ‖(p.direction_sq u).toLp _‖ = ‖u‖ := by
  let y := (p.direction_sq u).toLp _
  have he : ⟪y,y⟫ = ‖u‖^2 := by
    rw [L2.inner_def, ← p.direction_sq_eq u]
    apply integral_congr_ae
    filter_upwards [(p.direction_sq u).coeFn_toLp] with ω hω
    change y ω = _ at hω
    rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

variable [CompleteSpace V]

theorem projection (p : Projected D P z G J) (h : H) (u : V) :
    (∫ ω, D.score h ω * ⟪u,z (D.w ω)⟫ ∂P) = ⟪u, coefficient D P z h⟫ := by
  have hi : Integrable (fun ω => D.score h ω • z (D.w ω)) P := by
    have hm := (D.score_meas h).smul (p.meas.comp D.w_meas)
    refine (integrable_const G).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.score_bound h ω)).trans (p.bounded _)
  rw [coefficient, ← integral_inner hi]
  simp only [real_inner_smul_right]

theorem bessel (p : Projected D P z G J) (h : H) :
    ‖coefficient D P z h‖ ≤ ‖D.moment P h‖ := by
  let u := coefficient D P z h
  let y := (p.direction_sq u).toLp _
  have he : ⟪D.moment P h,y⟫ = ‖u‖^2 := by
    rw [L2.inner_def, ← real_inner_self_eq_norm_sq]
    change _ = ⟪u, coefficient D P z h⟫
    rw [← p.projection, score_weighted (p.direction u) (p.direction_int u)]
    apply integral_congr_ae
    filter_upwards [(p.direction_sq u).coeFn_toLp] with ω hω
    change y ω = _ at hω
    rw [hω, Real.inner_apply, mul_comm]
  have hu := abs_real_inner_le_norm (D.moment P h) y
  have hy : ‖y‖ = ‖u‖ := p.direction_norm u
  rw [he, hy, abs_of_nonneg (sq_nonneg _)] at hu
  change ‖u‖ ≤ _
  nlinarith [norm_nonneg (D.moment P h)]

end Projected
end AHT.Size
