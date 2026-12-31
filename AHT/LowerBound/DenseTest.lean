import AHT.LowerBound.DenseMoment

/-! Change of measure for a mixture of paired-sign alternatives. -/
noncomputable section
open MeasureTheory Real Finset
namespace AHT.LowerBound.Dense.Experiment

variable {K n : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    (E : Experiment μ K) {R : (Fin K → Bool) → Measure Z} [∀ θ, IsProbabilityMeasure (R θ)]
    (hr : ∀ θ, R θ = μ.withDensity (fun z => ENNReal.ofReal (E.likelihood θ z)))
    (T : Test (Fin n → Z))

theorem centered_test (x : Fin n → Z) : |T.reject x - 1/2| ≤ 1/2 := by
  rw [abs_le]
  constructor <;> linarith [(T.bounds x).1,(T.bounds x).2]

omit [IsProbabilityMeasure μ] in
private theorem integrable_test {f : (Fin n → Z) → ℝ}
    (h : Integrable f (Measure.pi fun _ => μ)) :
    Integrable (fun x => f x * (T.reject x - 1/2)) (Measure.pi fun _ => μ) :=
  h.mul_bdd (T.measurable.sub measurable_const).aestronglyMeasurable
    (c := 1/2) (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using centered_test T x)

include hr in
theorem one_test (θ : Fin K → Bool) :
    T.mean (Measure.pi (fun _ => R θ)) - 1/2 =
    ∫ x, (∏ i, E.likelihood θ (x i)) * (T.reject x - 1/2) ∂Measure.pi (fun _ => μ) := by
  have hi : Integrable (E.likelihood θ) μ :=
    (integrable_const _).add ((E.signal_mem θ).integrable (by norm_num))
  have hs := product_density hi (E.positive θ) (hr θ) n
  have he : (fun x : Fin n → Z => ∏ i, E.likelihood θ (x i)) = Match.ratio (signal E.U θ) 1 :=
    funext fun x => by simp [Match.ratio, likelihood]
  have h := Match.change_test (t := 1) T (E.signal_mem θ)
    (by rw [← he]; exact hs : Measure.pi (fun _ => R θ) = _)
    (fun x => by rw [← he]; exact prod_nonneg (fun _ _ => E.positive θ _))
  rw [← he] at h
  exact h

include hr in
theorem test_identity :
    (∑ θ, mass θ * T.mean (Measure.pi (fun _ => R θ))) - T.mean (Measure.pi (fun _ => μ)) =
      ∫ x, (E.mixture n x - 1) * (T.reject x - 1/2) ∂Measure.pi (fun _ => μ) := by
  have hi := (E.mixture_mem n).integrable (by norm_num)
  have ht := (T.integrable (Measure.pi fun _ => μ)).sub' (integrable_const (1/2:ℝ))
  simp only [sub_mul, one_mul]
  rw [integral_sub (integrable_test T hi) ht, integral_sub (T.integrable _) (integrable_const _)]
  have hh : (∫ x, E.mixture n x * (T.reject x - 1/2) ∂Measure.pi (fun _ => μ)) =
      ∑ θ, mass θ * (T.mean (Measure.pi (fun _ => R θ)) - 1/2) := by
    simp only [mixture, sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun θ _ => (integrable_test T
      ((E.sample_mem θ).integrable (by norm_num))).const_mul _)]
    exact sum_congr rfl fun θ _ => by rw [integral_const_mul, E.one_test hr T θ]
  rw [hh]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mass_sum, Test.mean,
    integral_const, probReal_univ, one_smul]
  ring

include hr in
theorem test_bound {b : ℝ} (hb : 0 < b)
    (he : exp ((n:ℝ)^2/2 * ∑ k, E.v k^2) ≤ 1 + b^2) :
    |(∑ θ, mass θ * T.mean (Measure.pi (fun _ => R θ))) - T.mean (Measure.pi (fun _ => μ))|
      ≤ b/2 := by
  have hi : MemLp (fun x => E.mixture n x - 1) 2 (Measure.pi fun _ => μ) :=
    (E.mixture_mem n).sub (memLp_const _)
  have hm := Match.abs_mean_le hb hi ((E.centered n).trans (by linarith))
  have hj := hi.integrable (by norm_num)
  rw [E.test_identity hr T]
  refine abs_integral_le_integral_abs.trans ((integral_mono (integrable_test T hj).abs
    (hj.abs.mul_const (1/2)) ?_).trans ?_)
  · intro x
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (centered_test T x) (abs_nonneg _)
  rw [integral_mul_const]
  linarith

end AHT.LowerBound.Dense.Experiment
