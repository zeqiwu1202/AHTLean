import Mathlib.Probability.Moments.Variance
import AHT.External.Empirical

/-! Chebyshev bound for the number of separated pairs in Appendix C. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace AHT.Regularization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ}

theorem count_failure {X : Fin m → Ω → ℝ} (hm : 0 < m)
    (hmeas : ∀ i, Measurable (X i)) (hbound : ∀ i x, X i x ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∀ i, 1/2 ≤ ∫ x, X i x ∂μ)
    (hi : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) :
    μ.real {x | ∑ i, X i x < (m:ℝ)/4} ≤ 4 / m := by
  let T := ∑ i, X i
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h2 (i) : MemLp (X i) 2 μ := by
    apply MemLp.of_bound (hmeas i).aestronglyMeasurable 1
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hbound i x).1]; exact (hbound i x).2
  have hT : MemLp T 2 μ := by
    rw [show T = fun x => ∑ i, X i x by funext x; simp [T,Finset.sum_apply]]
    exact memLp_finsetSum (f := X) Finset.univ fun i _ => h2 i
  have hv : variance T μ ≤ (m:ℝ)/4 := by
    rw [show T = ∑ i, X i from rfl,
      IndepFun.variance_sum (fun i _ => h2 i) (fun i _ j _ h => hi i j h)]
    calc
      _ ≤ ∑ _ : Fin m, (((1:ℝ)-0)/2)^2 :=
        Finset.sum_le_sum fun i _ => variance_le_sq_of_bounded
          (.of_forall (hbound i)) (hmeas i).aemeasurable
      _ = _ := by simp; ring
  have ht : (m:ℝ)/2 ≤ ∫ x, T x ∂μ := by
    simp only [T,Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (h2 i).integrable (by norm_num)]
    exact le_trans (by simp; linarith : (m:ℝ)/2 ≤ ∑ _ : Fin m, (1:ℝ)/2)
      (Finset.sum_le_sum fun i _ => hmean i)
  have hb := meas_ge_le_variance_div_sq hT (by positivity : 0 < (m:ℝ)/4)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hr
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (hr.trans ((div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)))
  intro x hx
  change (m:ℝ)/4 ≤ |T x - ∫ y, T y ∂μ|
  have hx' : T x < (m:ℝ)/4 := by simp only [T,Finset.sum_apply]; exact hx
  exact le_trans (by linarith) (neg_le_abs _)

end AHT.Regularization
