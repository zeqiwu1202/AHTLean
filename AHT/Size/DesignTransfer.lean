import AHT.Size.Projector
import AHT.Size.Transfer

/-! # Feasible statistic on the extended NPQIV sample -/

open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

open Coupling Transfer

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design H X W Z} {P : Measure Z} [IsProbabilityMeasure P]
  {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

def obs (D : Design H X W Z) (z : W → V) (h : H) (ω : Z) := D.score h ω • z (D.w ω)

def observed (D : Design H X W Z) (z : W → V) (h : H)
    (i : Fin n) (ω : Fin n → Z × ℝ) := obs D z h (ω i).1

/-- Evaluate a statistic using either the feasible or the population operator. -/
def stat (D : Design H X W Z) (z : W → V) (h : H) (A : V →L[ℝ] F) (s : ℝ)
    (ω : Fin n → Z × ℝ) :=
  (∑ i, ∑ j ∈ univ.erase i, ⟪A (observed D z h i ω), A (observed D z h j ω)⟫) /
    n / (weight D.τ * s)

variable [CompleteSpace V] [CompleteSpace F] {z : W → V} {G K : ℝ}

theorem difference (D : Design H X W Z) (z : W → V) (h : H)
    (A B : V →L[ℝ] F) (s : ℝ) (ω : Fin n → Z × ℝ) :
    stat D z h B s ω - stat D z h A s ω =
      offDiag (fun i => observed D z h i ω)
        ((adjoint B).comp B - (adjoint A).comp A) / (weight D.τ * s) := by
  simp only [stat, Transfer.offDiag, ContinuousLinearMap.sub_apply, comp_apply, inner_sub_right,
    adjoint_inner_right, sum_sub_distrib, sub_div]

namespace Projected

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

omit [IsProbabilityMeasure P] [CompleteSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem obs_bound (p : Projected D P z G K) (h : H) (ω : Z) :
    ‖obs D z h ω‖ ≤ G := by
  rw [obs, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (D.score_bound h ω)).trans (p.bounded _)

omit [IsProbabilityMeasure P] [CompleteSpace V] in
theorem obs_meas (p : Projected D P z G K) (h : H) :
    Measurable (obs D z h) := (D.score_meas _).smul (p.meas.comp D.w_meas)

omit [CompleteSpace V] in
theorem obs_law (p : Projected D P z G K) (h : H) (i : Fin n) :
    IdentDistrib (observed D z h i) (obs D z h) (extension P n) P := by
  have hm := (p.obs_meas h).comp (evaluation (P := P) i).measurable
  refine ⟨hm.aemeasurable, (p.obs_meas h).aemeasurable, ?_⟩
  change (extension P n).map (obs D z h ∘ (fun ω : Fin n → Z × ℝ => (ω i).1)) = _
  rw [← Measure.map_map (p.obs_meas h) (evaluation (P := P) i).measurable,
    (evaluation (P := P) i).map_eq]

omit [CompleteSpace V] [SecondCountableTopology V] in
theorem obs_second (p : Projected D P z G K) (h : H) :
    (∫ ω, ‖obs D z h ω‖ ^ 2 ∂P) ≤ K := by
  have hi : Integrable (fun ω => ‖z (D.w ω)‖ ^ 2) P := by
    refine (integrable_const (G^2)).mono'
      (((p.meas.comp D.w_meas).norm.pow_const 2).aestronglyMeasurable)
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.bounded _) 2
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    (.of_forall fun ω => ?_)).trans p.trace.le
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [obs, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (D.score_bound h ω)

theorem majorized (p : Projected D P z G K) (hn : 0 < n)
    {s d C : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (h : H)
    (hm : (n : ℝ) * ‖coefficient D P z h‖ ^ 2 ≤ C ^ 2)
    (A : V →L[ℝ] F) (B : (Fin n → Z × ℝ) → V →L[ℝ] F) :
    Majorized (extension P n) (fun ω => stat D z h (B ω) s ω - stat D z h A s ω)
      {ω | ‖(adjoint (B ω)).comp (B ω) - (adjoint A).comp A‖ ≤ d}
      (d / (weight D.τ * s) * (K + C ^ 2 + G ^ 2)) := by
  have hi (i : Fin n) := (p.obs_meas h).comp (evaluation (P := P) i).measurable
  have hb (i : Fin n) (ω : Fin n → Z × ℝ) : ‖observed D z h i ω‖ ≤ G :=
    p.obs_bound h _
  have hind : iIndepFun (observed D z h) (extension P n) :=
    iIndepFun_pi (μ := fun _ : Fin n => P.prod uniform)
      (X := fun _ => obs D z h ∘ Prod.fst)
      (fun _ => ((p.obs_meas h).comp measurable_fst).aemeasurable)
  simp_rw [difference]
  refine Transfer.majorized hn (observed D z h)
    (fun i => (integrable_const G).mono' (hi i).aestronglyMeasurable (.of_forall (hb i)))
    ?_ (fun _ _ hij => hind.indepFun hij)
    _ (fun i => (p.obs_law h i).integral_eq) _ ?_ hd (sq_nonneg _) hs (weight_pos D)
    (p.obs_second h) hm (fun ω i => pow_le_pow_left₀ (norm_nonneg _) (hb i ω) _) _
  · intro i j
    refine (integrable_const (G * G)).mono'
      ((hi i).stronglyMeasurable.inner (𝕜 := ℝ) (hi j).stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (observed D z h i ω) (observed D z h j ω)).trans
      (mul_le_mul (hb i ω) (hb j ω) (norm_nonneg _) ((norm_nonneg _).trans (hb i ω)))
  · intro i
    exact ((p.obs_law h i).comp (show Measurable (fun v : V => ‖v‖^2) by fun_prop)).integral_eq

end Projected
end AHT.Size
