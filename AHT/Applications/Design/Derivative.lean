import AHT.Applications.Design.Coefficient
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Increasing a single price while holding the quality vector fixed.
The off-diagonal derivative includes the outside share and is bounded
uniformly by the absolute value of the random coefficient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.OwnPrice

variable {I : Type} [Fintype I] [DecidableEq I] {o i : I} {p x : I → ℝ} {m a t : ℝ}


def prices (p : I → ℝ) (o : I) (t : ℝ) (i : I) := p i + if i = o then t else 0

def value (p x : I → ℝ) (a : ℝ) (i : I) := x i + a*p i

def demand (m : ℝ) (p x : I → ℝ) (i : I) :=
  ∫ a, weight (value p x a) i ∂gaussianReal m Logit.variance

omit [DecidableEq I] in
theorem weight_le (x : I → ℝ) (i : I) : weight x i ≤ 1 :=
  (div_le_one ((exp_pos _).trans_le (bound x i))).mpr (bound x i)

omit [DecidableEq I] in
theorem int (m : ℝ) (p x : I → ℝ) (i : I) :
    Integrable (fun a => weight (value p x a) i) (gaussianReal m Logit.variance) := by
  have hm : Measurable (fun a => weight (value p x a) i) := by
    unfold weight mass value
    fun_prop
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun a =>
    (Real.norm_of_nonneg (positive _ _).le).trans_le (weight_le _ _))

omit [Fintype I] in
theorem du (o : I) (p x : I → ℝ) (a t : ℝ) (j : I) :
    HasDerivAt (fun s => exp (value (prices p o s) x a j))
      (if j = o then exp (value (prices p o t) x a j) * a else 0) t := by
  by_cases h : j = o
  · subst j
    simpa only [value,prices,if_pos rfl,mul_one] using
      ((((hasDerivAt_id' t).const_add (p o)).const_mul a).const_add (x o)).exp
  simp only [value,prices,if_neg h]
  exact hasDerivAt_const _ _

theorem dm (o : I) (p x : I → ℝ) (a t : ℝ) :
    HasDerivAt (fun s => mass (value (prices p o s) x a))
      (exp (value (prices p o t) x a o) * a) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => du o p x a t j)
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_pos,mass] using h

theorem dw (h : i ≠ o) (p x : I → ℝ) (a t : ℝ) :
    HasDerivAt (fun s => weight (value (prices p o s) x a) i)
      (-(a * (weight (value (prices p o t) x a) i *
            weight (value (prices p o t) x a) o))) t := by
  have hi := du o p x a t i
  rw [if_neg h] at hi
  have hp := (exp_pos _).trans_le (bound (value (prices p o t) x a) o)
  unfold weight
  convert hi.div (dm o p x a t) hp.ne' using 1
  ring

theorem dg (h : i ≠ o) (p x : I → ℝ) (m t : ℝ) :
    HasDerivAt (fun s => demand m (prices p o s) x i)
      (∫ a, -(a * (weight (value (prices p o t) x a) i *
        weight (value (prices p o t) x a) o)) ∂gaussianReal m Logit.variance) t := by
  have hi : Integrable (fun a : ℝ => a) (gaussianReal m Logit.variance) :=
    integrable_of_mem_interior_integrableExpSet (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s a => weight (value (prices p o s) x a) i)
    (F' := fun s a => -(a * (weight (value (prices p o s) x a) i *
      weight (value (prices p o s) x a) o)))
    (μ := gaussianReal m Logit.variance) (bound := fun a => ‖a‖)
    (univ_mem : univ ∈ 𝓝 t) (.of_forall fun s => (int m _ _ _).aestronglyMeasurable)
    (int m _ _ _) ?_ ?_ hi.norm (.of_forall fun a s _ => dw h p x a s)).2
  · unfold weight value mass
    fun_prop
  filter_upwards with a s _
  rw [norm_neg,norm_mul,Real.norm_of_nonneg (mul_nonneg (positive _ _).le (positive _ _).le)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact mul_le_one₀ (weight_le _ _) (positive _ _).le (weight_le _ _)

end AHT.Applications.Design.OwnPrice
