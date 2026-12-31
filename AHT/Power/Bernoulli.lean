import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A small-probability tail bound for independent indicator variables

The indicator case of Wainwright, Proposition 2.14, including the
second moment and the one-third term, follows from the Chernoff bound.
-/

namespace AHT.Power

noncomputable section

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Real

private theorem bernstein_exp {t : ℝ} (ht : 0 ≤ t) :
    (1-t/3)*(exp t-1-t) ≤ t^2/2 := by
  let f := fun x : ℝ => 6+4*x+x*x-(6-2*x)*exp x
  let g := fun x : ℝ => 4+2*x-(4-2*x)*exp x
  have hg : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => 2-2*(1-x)*exp x)
    · intro x
      have u := hasDerivAt_id' x
      convert (((u.const_mul 2).const_add 4).sub
        (((u.const_mul 2).const_sub 4).mul (Real.hasDerivAt_exp x))) using 1
      ring
    · intro x
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
      rw [← exp_add,neg_add_cancel,exp_zero] at h
      change 0 ≤ 2-2*(1-x)*exp x
      linarith
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    have u := hasDerivAt_id' x
    convert ((((u.const_mul 4).const_add 6).add (u.mul u)).sub
      (((u.const_mul 2).const_sub 6).mul (Real.hasDerivAt_exp x))) using 1
    unfold g; ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hf x).deriv]
    exact (show 0 = g 0 by simp [g]).le.trans (hg (interior_subset hx))
  have h := hm (Set.self_mem_Ici) ht ht
  simp [f] at h
  linarith

theorem bernoulli_mgf {X : Ω → ℝ} (hm : Measurable X) (hb : ∀ ω, X ω = 0 ∨ X ω = 1)
    {p t : ℝ} (ht : 0 ≤ t) (hp : ∫ ω, X ω ∂P ≤ p) :
    mgf X P t ≤ Real.exp ((Real.exp t - 1) * p) := by
  have hi : Integrable X P := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
    rcases hb ω with h | h <;> simp [h]
  have he (ω : Ω) : Real.exp (t * X ω) = 1 + (Real.exp t - 1) * X ω := by
    rcases hb ω with h | h <;> simp [h]
  have hc : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  unfold mgf
  simp only [he]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hp hc) 1).trans
    (by rw [add_comm]; exact Real.add_one_le_exp _)

theorem bernoulli_upper {n : ℕ} {X : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hi : iIndepFun X P) {p ε : ℝ} (hp : ∀ i, ∫ ω, X i ω ∂P = p)
    (hp₀ : 0 ≤ p) (he : 0 < ε) :
    P.real {ω | (n:ℝ)*(p+ε) ≤ ∑ i, X i ω} ≤ Real.exp (-(n * ε^2)/(2*(p+ε/3))) := by
  let b := (n:ℝ)*(p+ε)
  let d := p+ε/3
  have hd : 0 < d := by unfold d; positivity
  let t := ε/d
  have ht : 0 ≤ t := by unfold t; positivity
  have hm' : Measurable (∑ i, X i) := by
    simpa only [← Finset.sum_apply] using Finset.measurable_fun_sum Finset.univ (fun i _ => hm i)
  have hint : Integrable (fun ω => Real.exp (t * (∑ i, X i) ω)) P := by
    refine (integrable_const (Real.exp (t*n))).mono'
      ((measurable_const.mul hm').exp.aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp,
        Finset.sum_apply]
    apply mul_le_mul_of_nonneg_left _ ht
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rcases hb i ω with h | h <;> simp [h]
      _ = _ := by simp
  have hmgf : mgf (∑ i, X i) P t ≤ Real.exp ((Real.exp t - 1) * n * p) := by
    rw [hi.mgf_sum hm]
    refine (Finset.prod_le_prod (fun _ _ => mgf_nonneg)
      (fun i _ => bernoulli_mgf (hm i) (hb i) ht (hp i).le)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have h := (measure_ge_le_exp_mul_mgf b ht hint).trans
    (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
  refine (measureReal_mono (μ := P) ?_).trans (h.trans ?_)
  · intro ω hω
    change b ≤ (∑ i, X i) ω
    rw [Finset.sum_apply]
    exact hω
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hu : p = d*(1-t/3) := by
      have hdt : d*t = ε := by unfold t; field_simp
      have : d = p+ε/3 := rfl
      linarith
    have h' := mul_le_mul_of_nonneg_left (bernstein_exp ht) (mul_nonneg (Nat.cast_nonneg n) hd.le)
    calc
      _ = (n:ℝ)*p*(exp t-1-t)-n*t*ε := by unfold b; ring
      _ = (n:ℝ)*d*((1-t/3)*(exp t-1-t))-n*t*ε := by rw [hu]; ring
      _ ≤ (n:ℝ)*d*(t^2/2)-n*t*ε := by linarith
      _ = -(n*ε^2)/(2*d) := by unfold t; field_simp; ring

end
end AHT.Power
