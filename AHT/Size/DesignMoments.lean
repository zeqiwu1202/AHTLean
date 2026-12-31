import AHT.Size.Design
import AHT.Size.DeJong
import AHT.Size.Restricted

/-! # Null moments of projected instruments in the NPQIV model -/

open Filter Set MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design H X W Z} {P : Measure Z} [IsProbabilityMeasure P] {h : H}

theorem score_binary (D : Design H X W Z) (h : H) (z : Z) :
    Restricted.Binary D.τ (D.score h z) := by
  by_cases hz : z ∈ D.below h <;> simp [Restricted.Binary, Design.score, hz]

theorem score_int (D : Design H X W Z) (P : Measure Z) [IsProbabilityMeasure P] (h : H) :
    Integrable (D.score h) P :=
  (integrable_const (1 : ℝ)).mono' (D.score_meas h).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact D.score_bound h z)

theorem score_weighted {f : Z → ℝ} (hf : Measurable[D.info] f) (hi : Integrable f P)
    (h : H) :
    (∫ z, D.score h z * f z ∂P) = ∫ z, D.moment P h z * f z ∂P := by
  have hp : Integrable (D.score h * f) P := hi.bdd_mul (D.score_meas h).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact D.score_bound h z)
  have he := condExp_mul_of_stronglyMeasurable_right hf.stronglyMeasurable hp (score_int D P h)
  change (∫ z, (D.score h * f) z ∂P) = _
  rw [← integral_condExp (f := D.score h * f) D.info_le]
  apply integral_congr_ae
  filter_upwards [he, D.moment_ae P h] with z hz hM
  rw [hz, Pi.mul_apply, hM]

theorem null_weighted (hz : D.moment P h = 0)
    {f : Z → ℝ} (hf : Measurable[D.info] f) (hi : Integrable f P) :
    (∫ z, D.score h z * f z ∂P) = 0 := by
  rw [score_weighted hf hi h, hz]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with z h0
  rw [h0, Pi.zero_apply, zero_mul]

theorem null_square (hz : D.moment P h = 0)
    {f : Z → ℝ} (hf : Measurable[D.info] f) (hi : Integrable f P) :
    (∫ z, D.score h z ^ 2 * f z ∂P) = D.τ * (1-D.τ) * ∫ z, f z ∂P := by
  have hp : Integrable (fun z => D.score h z * f z) P :=
    hi.bdd_mul (D.score_meas h).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact D.score_bound h z)
  simp_rw [fun z => Restricted.square (score_binary D h z), add_mul, mul_assoc (1 - 2 * D.τ)]
  rw [integral_add (hp.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    null_weighted hz hf hi, mul_zero, zero_add]

def weight (τ : ℝ) := τ * (1 - τ)

theorem weight_pos (D : Design H X W Z) : 0 < weight D.τ :=
  mul_pos D.level.1 (sub_pos.mpr D.level.2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] {z : W → V} {G J : ℝ}

/-- Projected instrument in population coordinates. -/
structure Projected (D : Design H X W Z) (P : Measure Z) (z : W → V) (G J : ℝ) : Prop where
  meas : Measurable z
  bounded : ∀ w, ‖z w‖ ≤ G
  isotropic : ∀ u v, (∫ ω, ⟪u, z (D.w ω)⟫ * ⟪v,z (D.w ω)⟫ ∂P) = ⟪u,v⟫
  trace : (∫ ω, ‖z (D.w ω)‖ ^ 2 ∂P) = J

def standardized (D : Design H X W Z) (z : W → V) (h : H) (ω : Z) :=
  (D.score h ω / √(weight D.τ)) • z (D.w ω)

namespace Projected

omit [IsProbabilityMeasure P] [BorelSpace V] [SecondCountableTopology V] in
theorem info (p : Projected D P z G J) : Measurable[D.info] (fun ω => z (D.w ω)) :=
  p.meas.comp (Measurable.of_comap_le le_rfl)

omit [IsProbabilityMeasure P] in
theorem direction (p : Projected D P z G J) (u : V) :
    Measurable[D.info] (fun ω => ⟪u,z (D.w ω)⟫) :=
  (stronglyMeasurable_const.inner (𝕜 := ℝ) p.info.stronglyMeasurable).measurable

omit [IsProbabilityMeasure P] [BorelSpace V] [SecondCountableTopology V] in
theorem direction_bound (p : Projected D P z G J) (u : V) (ω : Z) :
    |⟪u, z (D.w ω)⟫| ≤ ‖u‖ * G :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (p.bounded _) (norm_nonneg _))

theorem direction_int (p : Projected D P z G J) (u : V) :
    Integrable (fun ω => ⟪u,z (D.w ω)⟫) P :=
  (integrable_const _).mono' ((p.direction u).mono D.info_le le_rfl).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact p.direction_bound u ω)

omit [IsProbabilityMeasure P] in
theorem measurable (p : Projected D P z G J) (h : H) : Measurable (standardized D z h) :=
  ((D.score_meas _).div measurable_const).smul (p.meas.comp D.w_meas)

omit [IsProbabilityMeasure P] [BorelSpace V] [SecondCountableTopology V] in
theorem bound (p : Projected D P z G J) (h : H) (ω : Z) :
    ‖standardized D z h ω‖ ≤ G / √(weight D.τ) := by
  rw [standardized, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (D.score_bound h ω)).trans
    (p.bounded _)) (sqrt_nonneg _)


theorem centered [CompleteSpace V] (p : Projected D P z G J) (hz : D.moment P h = 0) :
    (∫ ω, standardized D z h ω ∂P) = 0 := by
  have hi : Integrable (standardized D z h) P :=
    (integrable_const _).mono' (p.measurable h).aestronglyMeasurable (.of_forall (p.bound h))
  apply ext_inner_left ℝ
  intro u
  rw [← integral_inner hi, inner_zero_right]
  simp only [standardized, real_inner_smul_right, div_mul_eq_mul_div, integral_div,
    null_weighted hz (p.direction u) (p.direction_int u), zero_div]

theorem isotropic_standardized (p : Projected D P z G J) (hz : D.moment P h = 0) (u v : V) :
    (∫ ω, ⟪u,standardized D z h ω⟫ * ⟪v,standardized D z h ω⟫ ∂P) = ⟪u,v⟫ := by
  have hm := (p.direction u).mul (p.direction v)
  have hi := (p.direction_int v).bdd_mul ((p.direction u).mono D.info_le le_rfl).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact p.direction_bound u ω)
  have he (ω : Z) : ⟪u,standardized D z h ω⟫ * ⟪v,standardized D z h ω⟫ =
      (D.score h ω ^ 2 * (⟪u,z (D.w ω)⟫ * ⟪v,z (D.w ω)⟫)) / weight D.τ := by
    rw [standardized, real_inner_smul_right, real_inner_smul_right,
      mul_mul_mul_comm, ← sq, div_pow, sq_sqrt (weight_pos D).le, div_mul_eq_mul_div]
  simp_rw [he]
  rw [integral_div, null_square hz hm hi, p.isotropic, ← weight, mul_div_cancel_left₀ _ (weight_pos D).ne']

omit [SecondCountableTopology V] in
theorem trace_standardized (p : Projected D P z G J) (hz : D.moment P h = 0) :
    (∫ ω, ‖standardized D z h ω‖ ^ 2 ∂P) = J := by
  have hm : Measurable[D.info] (fun ω => ‖z (D.w ω)‖ ^ 2) := (show Measurable (fun y : V => ‖y‖ ^ 2) by fun_prop).comp p.info
  have hi : Integrable (fun ω => ‖z (D.w ω)‖ ^ 2) P := by
    refine (integrable_const (G^2)).mono' (hm.mono D.info_le le_rfl).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.bounded _) 2
  simp only [standardized, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    sq_sqrt (weight_pos D).le, div_mul_eq_mul_div]
  rw [integral_div, null_square hz hm hi, p.trace]
  exact mul_div_cancel_left₀ _ (weight_pos D).ne'

end Projected
end AHT.Size
