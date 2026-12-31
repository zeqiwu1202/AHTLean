import AHT.Applications.Design.Logit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A uniform comparison between two logit vectors. The number of
alternatives includes the outside option. This step permits normal
price coefficients of either sign. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace OwnPrice
variable {I : Type} [Fintype I] {a t : ℝ}

def mass (v : I → ℝ) := ∑ j, exp (v j)
def weight (v : I → ℝ) (j : I) := exp (v j) / mass v
def blend (v r : I → ℝ) (t : ℝ) (j : I) := (1-t)*v j + t*r j

theorem bound (v : I → ℝ) (j : I) : exp (v j) ≤ mass v :=
  Finset.single_le_sum (s := Finset.univ) (f := fun j => exp (v j)) (fun _ _ => (exp_pos _).le)
    (Finset.mem_univ j)

theorem positive (v : I → ℝ) (j : I) : 0 < weight v j :=
  div_pos (exp_pos _) ((exp_pos _).trans_le (bound v j))

theorem exp_four : (26:ℝ) < exp 4 := by
  have h : 5/2 < exp 1 := by linarith [exp_one_gt_d9]
  calc
    26 < (5/2:ℝ)^4 := by norm_num
    _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) h.le _
    _ = exp 4 := by rw [← exp_nat_mul]; norm_num

omit [Fintype I] in
theorem blend_exp (v r : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1) (D : ℝ) (j : I) (hr : r j ≤ 2) :
    exp (blend v r t j) ≤ exp (t*(2-D)) * ((1-t)*exp (v j) + t*exp D) := by
  have h := convexOn_exp.2 (mem_univ (v j)) (mem_univ D) (sub_nonneg.mpr ht.2)
    ht.1 (sub_add_cancel 1 t)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (exp_pos (t*(2-D))).le)
  rw [← exp_add]
  apply exp_le_exp.mpr
  simp only [smul_eq_mul,blend]
  nlinarith [ht.1]

theorem mass_upper (v r : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hr : ∀ j, r j ≤ 2)
    (hn : Fintype.card I ≤ 26) (hv : 0 < mass v) :
    mass (blend v r t) ≤ exp (t*(2-(log (mass v)-4))) * mass v := by
  let D := log (mass v)-4
  have hb : (Fintype.card I : ℝ)*exp D ≤ mass v := by
    have hc : (Fintype.card I : ℝ) ≤ 26 := by exact_mod_cast hn
    unfold D
    rw [exp_sub,exp_log hv]
    exact (mul_le_mul_of_nonneg_right (hc.trans exp_four.le) (by positivity : 0 ≤ mass v / exp 4)).trans_eq
      (mul_div_cancel₀ _ (exp_pos 4).ne')
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => blend_exp v r ht D j (hr j)))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  change (1-t)*mass v + (Fintype.card I : ℝ)*(t*exp D) ≤ mass v
  nlinarith [ht.1]

theorem contraction (v r : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : ∀ j, r j ∈ Icc (-3:ℝ) 2) (hn : Fintype.card I ≤ 26) (i : I) :
    exp (-9*t)*weight v i ≤ weight (blend v r t) i := by
  have hv := (exp_pos _).trans_le (bound v i)
  have hw := (exp_pos _).trans_le (bound (blend v r t) i)
  have hi : v i ≤ log (mass v) := (le_log_iff_exp_le hv).mpr (bound v i)
  rw [weight,weight,← mul_div_assoc,div_le_div_iff₀ hv hw]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mass_upper v r ht (fun j => (hr j).2) hn hv) (by positivity))
  rw [← mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ hv.le
  apply exp_le_exp.mpr
  unfold blend
  nlinarith [ht.1,(hr i).1]

end OwnPrice
end AHT.Applications.Design
