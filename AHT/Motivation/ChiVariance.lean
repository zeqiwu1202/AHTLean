import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Fourth moment and variance of the squared Gaussian length. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace AHT.Motivation

theorem gauss_four :
    (∫ x, x ^ 4 ∂gaussianReal 0 1) = (3:ℝ) := by
  have e : (∫ x, x ^ 4 ∂gaussianReal 0 1) =
      iteratedDeriv 4 (mgf (fun x => x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  let f (x : ℝ) := exp (x ^ 2 / 2)
  have hf (x : ℝ) : HasDerivAt f (x * f x) x := by
    convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1
    simp only [f,Pi.pow_apply]
    ring
  have e1 : deriv f = fun x => x * f x := funext fun x => (hf x).deriv
  have h2 (x : ℝ) : HasDerivAt (fun t => t * f t) ((1 + x^2) * f x) x := by
    convert (hasDerivAt_id' x).mul (hf x) using 1
    ring
  have h3 (x : ℝ) : HasDerivAt (fun t => (1 + t^2) * f t) ((3*x + x^3) * f x) x := by
    convert ((((hasDerivAt_id' x).pow 2).const_add 1).mul (hf x)) using 1
    simp only [Pi.pow_apply]
    ring
  have h4 := (((hasDerivAt_id' (0:ℝ)).const_mul 3).add
    ((hasDerivAt_id' (0:ℝ)).pow 3)).mul (hf 0)
  rw [e,mgf_fun_id_gaussianReal]
  simp only [zero_mul,zero_add,NNReal.coe_one,one_mul]
  change iteratedDeriv 4 f 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,
    e1,funext (fun t => (h2 t).deriv),funext (fun t => (h3 t).deriv)]
  simpa [f] using h4.deriv

theorem gauss_square : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
  haveI : ENNReal.HolderTriple 4 4 2 := by
    constructor
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  simpa [sq,Pi.mul_def] using h.mul h

theorem gauss_variance : Var[fun x : ℝ => x^2; gaussianReal 0 1] = 2 := by
  have he : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by
    simpa using (variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp))).symm
  rw [variance_eq_sub gauss_square,he]
  simp only [Pi.pow_def, ← pow_mul,show 2*2 = (4:ℕ) by decide,gauss_four]
  norm_num

theorem chi_variance (j : ℕ) :
    Var[fun x => ‖x‖^2; stdGaussian (EuclideanSpace ℝ (Fin j))] = 2*j := by
  rw [← map_pi_eq_stdGaussian,variance_map (by fun_prop) (by fun_prop)]
  have h := variance_sum_pi (μ := fun _ : Fin j => gaussianReal 0 1)
    (X := fun _ x => x ^ 2) (fun _ => gauss_square)
  simp only [gauss_variance,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [mul_comm,← h]
  congr 1
  ext x
  simp [EuclideanSpace.norm_sq_eq]

end AHT.Motivation
