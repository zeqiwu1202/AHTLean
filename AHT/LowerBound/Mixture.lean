import Mathlib.MeasureTheory.Integral.Pi

/-!
# Second moment of a finite mixture of product likelihood ratios

For the dense lower bound in Appendix A, take μ to be the reference law,
Θ the set of paired sign vectors, p their probabilities, and L θ the
single-observation likelihood ratio. The identity holds for any real weights.

For the likelihood interpretation, the single-observation cross
products must be integrable and the sample likelihood must factor.
For probability weights the second moment then equals 1 + χ².
-/

open MeasureTheory

namespace AHT

variable {Z Θ : Type*} [MeasurableSpace Z] [Fintype Θ]
variable (μ : Measure Z) [IsProbabilityMeasure μ]

/-- Fix both sign vectors before integrating over the sample. -/
theorem iid_cross_moment (n : ℕ) (f g : Z → ℝ)
    (h : Integrable (fun z => f z * g z) μ) :
    Integrable (fun x : Fin n → Z => ∏ i, f (x i) * g (x i))
      (Measure.pi fun _ => μ) ∧
    (∫ x : Fin n → Z, ∏ i, f (x i) * g (x i) ∂(Measure.pi fun _ => μ)) =
      (∫ z, f z * g z ∂μ) ^ n := by
  constructor
  · exact Integrable.fintype_prod (f := fun _ z => f z * g z) (fun _ => h)
  · simpa only [Fintype.card_fin] using
      (integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun z => f z * g z))

/-- Take the power n inside the double sum over the two independent sign vectors. -/
theorem mixture_second_moment (n : ℕ) (p : Θ → ℝ) (L : Θ → Z → ℝ)
    (h : ∀ a b, Integrable (fun z => L a z * L b z) μ) :
    (∫ x : Fin n → Z, (∑ a, p a * ∏ i, L a (x i)) ^ 2 ∂(Measure.pi fun _ => μ)) =
      ∑ a, ∑ b, (p a * p b) * (∫ z, L a z * L b z ∂μ) ^ n := by
  let T (a b : Θ) (x : Fin n → Z) := (p a * p b) * ∏ i, L a (x i) * L b (x i)
  have expand (x : Fin n → Z) :
      (∑ a, p a * ∏ i, L a (x i)) ^ 2 = ∑ a, ∑ b, T a b x := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold T
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm (p a) _ (p b)]
  have hT (a b : Θ) : Integrable (T a b) (Measure.pi fun _ => μ) :=
    (iid_cross_moment μ n (L a) (L b) (h a b)).1.const_mul (p a * p b)
  simp_rw [expand]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hT a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hT a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold T
  rw [integral_const_mul, (iid_cross_moment μ n (L a) (L b) (h a b)).2]

end AHT
