import AHT.Size.DesignTransfer
import AHT.Size.ProjectedCoupling

/-! # The oracle, auxiliary statistic and their scaled difference -/

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

open Coupling

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design H X W Z} {P : Measure Z} [IsProbabilityMeasure P]
  {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

def statistic (z : W → V) (τ s : ℝ) (x : Fin n → W × Bool) :=
  (∑ i, ∑ j ∈ univ.erase i,
    centeredBool τ (x i).2 * centeredBool τ (x j).2 * ⟪z (x i).1, z (x j).1⟫) /
      (n * weight τ * s)

theorem statistic_meas [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {z : W → V} (hm : Measurable z) (τ s : ℝ) :
    Measurable (statistic (n := n) z τ s) := by
  have hx (i : Fin n) : Measurable (fun x : Fin n → W × Bool => z (x i).1) :=
    hm.comp (measurable_pi_apply i).fst
  have hy (i : Fin n) : Measurable (fun x : Fin n → W × Bool => centeredBool τ (x i).2) :=
    (show Measurable (centeredBool τ) from measurable_of_finite _).comp (measurable_pi_apply i).snd
  exact (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((hy i).mul (hy j)).mul ((hx i).stronglyMeasurable.inner (𝕜 := ℝ)
      (hx j).stronglyMeasurable).measurable).div measurable_const

def auxiliary (D : Design H X W Z) (z : W → V) (hₙ : H) (p : W → ℝ) (s : ℝ)
    (ω : Fin n → Z × ℝ) := statistic z D.τ s
      (fun i => (D.w (ω i).1, star D.w (hit D hₙ) p D.τ (ω i)))

theorem statistic_eq (D : Design H X W Z) (z : W → V) (A : V →L[ℝ] F) (h : H) (s : ℝ)
    (ω : Fin n → Z × ℝ) :
    stat D z h A s ω =
      statistic (A ∘ z) D.τ s (fun i => (D.w (ω i).1, hit D h (ω i).1)) := by
  simp only [stat, statistic, observed, obs, bool_score, map_smul, Function.comp_apply,
    real_inner_smul_left, real_inner_smul_right, div_div, mul_assoc, mul_left_comm]

theorem oracle_eq_stat (D : Design H X W Z) (z : W → V) (A : V →L[ℝ] F) (h : H)
    {s : ℝ} (hs : 0 < s) :
    Graph.oracle (n := n) (nullSample D (A ∘ z) h) (s ^ 2) = stat D z h A s := by
  funext ω
  simp only [Graph.oracle, nullSample, standardized, real_inner_smul_left, real_inner_smul_right,
    Function.comp_apply, stat, observed, obs, map_smul, sqrt_sq hs.le]
  have he (a b c : ℝ) : a / √(weight D.τ) * (b / √(weight D.τ) * c) =
      a * (b * c) / weight D.τ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', div_div,
      ← sq, sq_sqrt (weight_pos D).le]
  simp_rw [he, ← sum_div]
  ring

theorem coupling_eq (D : Design H X W Z) (z : W → V) (A : V →L[ℝ] F) (hₙ : H)
    (p : W → ℝ) {s : ℝ} (hs : 0 < s) (ω : Fin n → Z × ℝ) :
    stat D z hₙ A s ω - auxiliary D (A ∘ z) hₙ p s ω =
      Overlap.scaled (PairKernel.raw (coupledSample D (A ∘ z) hₙ p)) (n * weight D.τ * √(s^2)) ω := by
  rw [statistic_eq, auxiliary, statistic, statistic, ← sub_div, ← sum_sub_distrib,
    Overlap.scaled, sqrt_sq hs.le]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← sum_sub_distrib, ← sum_erase_add _ _ hi, PairKernel.raw, if_pos rfl, add_zero]
  refine sum_congr rfl ?_
  intro j hj
  simp only [PairKernel.raw, if_neg (mem_erase.mp hj).1.symm, PairKernel.K, coupledSample,
    coupledObservation, bool_score, sub_mul]

end AHT.Size
