import AHT.Examples.Fourier

/-! # High and low frequencies in the local single-index estimate -/

open MeasureTheory Real Module
noncomputable section
namespace AHT.Examples.Fourier

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  {μ : Measure X} {F : X → ℂ} {γ p δ d : ℝ}

theorem high [BorelSpace X] (hp : 0 ≤ p) (hd : 0 < δ) (d : ℝ) (hF : Integrable (energy p F) μ) :
    δ ^ (-d) * (∫ x in {x : X | 1 < δ * ‖x‖},
      (1 + δ ^ 2 * ‖x‖ ^ 2) ^ p * ‖F x‖ ^ 2 ∂μ) ≤
      2 ^ p * δ ^ (2 * p - d) * ∫ x, energy p F x ∂μ := by
  let S := {x : X | 1 < δ * ‖x‖}
  let C := 2 ^ p * δ ^ (2*p)
  have hc : 0 ≤ C := by unfold C; positivity
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_const.mul (by fun_prop))
  have h : (∫ x in S, (1 + δ ^ 2 * ‖x‖ ^ 2) ^ p * ‖F x‖ ^ 2 ∂μ)
      ≤ C * ∫ x, energy p F x ∂μ := by
    rw [← integral_const_mul]
    have he (x : X) : 0 ≤ energy p F x := by unfold energy; positivity
    apply le_trans _ (setIntegral_le_integral (s := S) (hF.const_mul C)
      (Filter.Eventually.of_forall fun x => mul_nonneg hc (he x)))
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)
      (hF.const_mul C).integrableOn
    filter_upwards [ae_restrict_mem hS] with x hx
    change 1 < δ * ‖x‖ at hx
    have h2 := one_le_pow₀ hx.le (n := 2)
    rw [mul_pow] at h2
    unfold C energy
    rw [← mul_assoc,show δ ^ (2*p) = (δ^2)^p by
      simpa only [Nat.cast_ofNat] using rpow_natCast_mul hd.le 2 p,
      ← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← mul_rpow (by positivity)
      (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply rpow_le_rpow (by positivity) _ hp
    linarith [sq_nonneg δ]
  apply (mul_le_mul_of_nonneg_left h (rpow_nonneg hd.le (-d))).trans
  unfold C
  rw [sub_eq_add_neg, rpow_add hd]
  exact le_of_eq (by ring)

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure]

def weight (γ p : ℝ) (x : X) := ‖x‖^γ / (1 + ‖x‖^2)^(p/2)
def amplitude (p : ℝ) (F : X → ℂ) (x : X) := (1 + ‖x‖ ^ 2) ^ (p/2) * ‖F x‖

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [MeasurableSpace X] in
theorem amplitude_sq (x : X) (p : ℝ) (F : X → ℂ) :
    amplitude p F x ^ 2 = energy p F x := by
  unfold amplitude energy
  rw [mul_pow, ← rpow_mul_natCast (by positivity)]
  norm_num

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [MeasurableSpace X] in
theorem weight_sq (γ p : ℝ) (x : X) :
    weight γ p x ^ 2 = ‖x‖^(2*γ) / (1+‖x‖^2)^p := by
  rw [weight,div_pow,← rpow_mul_natCast (norm_nonneg _), ← rpow_mul_natCast (by positivity)]
  push_cast
  rw [mul_comm γ,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem weight_L2 (hγ : γ < p - (finrank ℝ X : ℝ)/2) (hg : 0 < γ) :
    MemLp (weight γ p) 2 μ := by
  have hm : Continuous (weight (X := X) γ p) := by
    unfold weight
    exact (continuous_norm.rpow_const fun _ => Or.inr hg.le).div
      ((show Continuous (fun x : X => (1:ℝ)+‖x‖^2) by fun_prop).rpow_const (fun _ => Or.inl (by positivity)))
      (fun _ => by positivity)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (integrable_rpow_neg_one_add_norm_sq (μ := μ)
    (show (finrank ℝ X : ℝ) < 2*(p-γ) by linarith)).mono'
    (hm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),weight_sq,
    show -(2*(p-γ))/2 = γ-p by ring,rpow_sub (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.rpow_mul (norm_nonneg _) 2 γ,Real.rpow_two]
  exact rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) hg.le

theorem low (hγ : γ < p - (finrank ℝ X : ℝ)/2) (hg : 0 < γ) (h1 : γ ≤ 1)
    (hd : 0 < δ) (hm : AEStronglyMeasurable F μ) (hF : Integrable (energy p F) μ) :
    (∫ x in {x : X | δ * ‖x‖ ≤ 1}, δ * ‖x‖ * ‖F x‖ ∂μ) ≤
      δ ^ γ * (√(∫ x, energy p F x ∂μ) * √(∫ x, weight γ p x ^ 2 ∂μ)) := by
  let S := {x : X | δ * ‖x‖ ≤ 1}
  have hS : MeasurableSet S := measurableSet_le (measurable_const.mul (by fun_prop)) measurable_const
  have ha : MemLp (amplitude p F) 2 μ := by
    have hf : Continuous (fun x : X => (1 + ‖x‖ ^ 2) ^ (p/2)) := by
      exact (continuous_const.add (continuous_norm.pow 2)).rpow_const (fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖))))
    apply (memLp_two_iff_integrable_sq (f := amplitude p F) (hf.aestronglyMeasurable.mul hm.norm)).mpr
    simp_rw [amplitude_sq]
    exact hF
  have hb : MemLp (weight γ p) 2 μ := weight_L2 hγ hg
  have hA (x : X) : 0 ≤ amplitude p F x := by unfold amplitude; positivity
  have hB (x : X) : 0 ≤ weight γ p x := by unfold weight; positivity
  have hc := cauchy ha hb hA hB
  simp_rw [amplitude_sq] at hc
  have hi := (ha.integrable_mul hb).const_mul (δ^γ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (rpow_nonneg hd.le γ))
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := S) hi
    (Filter.Eventually.of_forall fun x => mul_nonneg (rpow_nonneg hd.le γ)
      (mul_nonneg (hA x) (hB x))))
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)
    hi.integrableOn
  filter_upwards [ae_restrict_mem hS] with x hx
  have ht := rpow_le_rpow_of_exponent_ge' (x := δ * ‖x‖) (by positivity) hx hg.le h1
  rw [rpow_one, mul_rpow hd.le (norm_nonneg _)] at ht
  apply (mul_le_mul_of_nonneg_right ht (norm_nonneg (F x))).trans
  unfold amplitude weight
  simp only [Pi.mul_apply]
  exact le_of_eq (by field_simp)

end AHT.Examples.Fourier
