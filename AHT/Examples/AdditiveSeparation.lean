import AHT.Examples.AdditiveIntegral
import Mathlib.Probability.Independence.Integration

/-! # A normalized additive separation certificate in the rectangle measure -/

open Finset MeasureTheory ProbabilityTheory Real
noncomputable section
namespace AHT.Examples.Additive

variable {n : ℕ} {X : Type*} [MeasurableSpace X] {P : Measure (Fin n → X)}
  [IsProbabilityMeasure P] {ψ : Fin n → X → ℝ}

omit [IsProbabilityMeasure P] in
theorem tensor_norm (hind : iIndepFun (fun i => Function.eval i) P)
    (hp : ∀ i, Measurable (ψ i)) :
    (∫ x, |tensor ψ x| ∂P) = ∏ i, ∫ x, |ψ i (x i)| ∂P := by
  simp only [tensor,Finset.abs_prod]
  exact hind.integral_fun_prod_comp (f := fun i x => |ψ i x|)
    (fun i => (measurable_pi_apply i).aemeasurable)
    (fun i => by simpa only [norm_eq_abs] using ((hp i).norm.aestronglyMeasurable (μ := P.map (Function.eval i))))

theorem separation [Nonempty (Fin n)] {K : Type*} [Fintype K]
    (hind : iIndepFun (fun i => Function.eval i) P)
    (hp : ∀ i, Measurable (ψ i)) (hc : ∀ i, (∫ x, ψ i (x i) ∂P) = 0)
    (hn : ∀ i, 0 < ∫ x, |ψ i (x i)| ∂P) {M : ℝ} (hm : 0 < M)
    (hb : ∀ x, |tensor ψ x| ≤ M) {V : ℝ} (hV : 0 < V) :
    let μ := ENNReal.ofReal V • P
    let v := fun x => tensor ψ x / (∫ y, |tensor ψ y| ∂μ)
    (∫ x, |v x| ∂μ) = 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {φ : (Fin n → X) → ℝ} (z : Fin n → X),
      Measurable φ → Integrable φ μ → (∀ s, Integrable (term φ ψ z s) P) →
      ∀ {a : ℝ} {f : K → (Fin n → X) → ℝ} {t : K → Finset (Fin n)},
      (∀ k, Depends (f k) (t k)) → Blocks t → φ = sumBlocks a f →
      ∀ δ : ℝ, c * δ ≤ distance μ φ 0 v δ := by
  intro μ v
  let N := ∫ x, |tensor ψ x| ∂μ
  have hN : 0 < N := by
    unfold N μ
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hV.le,tensor_norm hind hp]
    exact mul_pos hV (prod_pos fun i _ => hn i)
  have he : (∫ x, |v x| ∂μ) = 1 := normalized (v := tensor ψ) hN
  have ht : Measurable (tensor ψ) :=
    measurable_fun_prod _ fun i _ => (hp i).comp (measurable_pi_apply i)
  have hi : Integrable (tensor ψ) P := Integrable.of_bound ht.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa only [norm_eq_abs] using hb x)
  have hv : Integrable v μ := (hi.smul_measure ENNReal.ofReal_ne_top).div_const _
  have hb' : ∀ᵐ x ∂μ, |v x| ≤ M / N := by
    apply Filter.Eventually.of_forall
    intro x
    change |tensor ψ x / N| ≤ _
    rw [abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (hb x) hN.le
  have hs := square_pos hv hb' (by rw [he]; norm_num)
  refine ⟨he,_,div_pos hs (div_pos hm hN),?_⟩
  intro φ z hφ hφi hi' a f t hf hu heq δ
  refine dual hφi hv (div_pos hm hN) hb' ?_ (Filter.Eventually.of_forall fun _ => rfl) δ
  change (∫ x, φ x * (tensor ψ x / N) ∂(ENNReal.ofReal V • P)) ≤ 0
  have hz : (∫ x, φ x * tensor ψ x ∂P) = 0 := by
    cases hu with
    | additive ht => exact orthogonal hind hφ hp hc z hi' hf ht heq
    | partialLinear S hs hn ht => exact anchored hind hφ hp hc z hi' hf heq S hs hn ht
  simp only [← mul_div_assoc,integral_div,integral_smul_measure,hz,smul_zero,zero_div,le_refl]

end AHT.Examples.Additive
