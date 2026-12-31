import AHT.Common.Pairing.Endpoints
import AHT.Common.Pairing.TensorGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Each order-k Walsh test with k active bits has strictly positive mean -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open Set MeasureTheory AHT.Common.Spline AHT.Common.Support AHT.LowerBound.Bump

variable {κ L m d : ℕ}

theorem trunc_mean [NeZero κ] {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ x, trunc κ a x ∂unitLaw) = (1-a)^(κ+1) / (κ+1:ℝ) := by
  have h := (trunc κ a).continuous
  have hz : (∫ x in Ioc 0 a, trunc κ a x) = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc ?_).trans (by simp)
    exact fun _ hx => trunc_left hx.2
  rw [unitLaw,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 a)
      (h.intervalIntegrable a 1),intervalIntegral.integral_of_le ha.1,hz,zero_add,
    intervalIntegral.integral_of_le ha.2]
  have he := integral_pow_abs_sub_uIoc (a := a) (b := 1) κ
  rw [uIoc_of_le ha.2,abs_of_nonneg (sub_nonneg.mpr ha.2)] at he
  refine (setIntegral_congr_fun measurableSet_Ioc ?_).trans he
  intro x hx
  dsimp only
  rw [trunc_right hx.1.le,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]

theorem primitive_mean [NeZero κ] (L m : ℕ) :
    (∫ x, primitive κ L m x ∂unitLaw) = differences L m (κ+1) 1 / (κ+1:ℝ) := by
  have hi (a : ℝ) : Integrable (trunc κ a) unitLaw :=
    (trunc κ a).continuous.continuousOn.integrableOn_Icc
  have hb (n : ℕ) (h : n ≤ 2^L) : (n:ℝ) / ((2^L:ℕ):ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity : 0 < ((2^L:ℕ):ℝ))).mpr (Nat.cast_le.mpr h)⟩
  simp only [primitive,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.sub_apply]
  rw [integral_finsetSum _ ?_,differences,Finset.sum_div]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,integral_sub (hi _) (hi _),trunc_mean (hb _ i.isLt.le),
      trunc_mean (hb _ i.isLt)]
    ring
  · intro i _
    exact ((hi _).sub (hi _)).const_mul _

theorem factor_mean [NeZero κ] (hm : κ ≤ m) (h : (digitSet L (m-κ)).card = κ) :
    0 < ∫ x, factor κ L m x ∂unitLaw := by
  simp only [factor,if_neg hm.not_gt,ContinuousMap.smul_apply,smul_eq_mul]
  rw [integral_const_mul,primitive_mean]
  have := Nat.factorial_pos (order κ m).val
  exact mul_pos (by positivity) (div_pos (differences_pos h 1) (by positivity))

theorem column_mean [NeZero κ] {v : Fin d → ℕ} (hv : ∀ j, κ ≤ v j)
    (h : ∀ j, (digitSet L (v j-κ)).card = κ) :
    0 < ∫ x, column κ L v x ∂uniformCube d := by
  rw [cube_pi]
  change 0 < ∫ x : Point d, ∏ i, factor κ L (v i) (x i) ∂Measure.pi (fun _ => unitLaw)
  rw [integral_fintype_prod_eq_prod (fun i x => factor κ L (v i) x)]
  exact Finset.prod_pos fun i _ => factor_mean (hv i) (h i)

end
end AHT.Common.Pairing.Walsh
