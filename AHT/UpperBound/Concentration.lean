import AHT.External.Empirical
import Mathlib.MeasureTheory.Function.L2Space

/-! B.7(i), centering and application of Bousquet's inequality. -/
open MeasureTheory Filter Real
noncomputable section
namespace AHT.Empirical
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : I → Ω → ℝ} {B : ℝ}

omit [MeasurableSpace Ω] in
theorem supSum_nonneg (f : I → Ω → ℝ) (n : ℕ) (x : Fin n → Ω) :
    0 ≤ supSum f n x := Real.iSup_nonneg fun _ => abs_nonneg _

omit [MeasurableSpace Ω] in
theorem supSum_div (f : I → Ω → ℝ) (n : ℕ) {D : ℝ} (hd : 0 < D) (x : Fin n → Ω) :
    supSum (fun i z => f i z / D) n x = supSum f n x / D := by
  unfold supSum
  simp_rw [← Finset.sum_div, abs_div, abs_of_pos hd, div_eq_mul_inv,
    Real.iSup_mul_of_nonneg (inv_nonneg.mpr hd.le)]

theorem supSum_meas [Countable I] (hm : ∀ i, Measurable (f i)) (n : ℕ) :
    Measurable (supSum f n) := by
  apply Measurable.iSup
  intro i
  exact continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun k _ => (hm i).comp (measurable_pi_apply k))

omit [MeasurableSpace Ω] in
theorem bound_sum (h : ∀ i z, |f i z| ≤ B) (n : ℕ) (x : Fin n → Ω) (i : I) :
    |∑ k, f i (x k)| ≤ n * B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) fun k _ => h i (x k)

theorem supSum_integrable [Nonempty I] [Countable I] (hm : ∀ i, Measurable (f i))
    (h : ∀ i z, |f i z| ≤ B) (n : ℕ) (ν : Measure (Fin n → Ω)) [IsFiniteMeasure ν] :
    Integrable (supSum f n) ν := by
  refine (integrable_const (n * B)).mono' (supSum_meas hm n).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (supSum_nonneg _ _ _)]
  exact ciSup_le (bound_sum h n x)

theorem norm_center (h : ∀ i z, |f i z| ≤ B) (i : I) (z : Ω) :
    |center μ f i z| ≤ 2 * B := by
  have hi : |∫ y, f i y ∂μ| ≤ B := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have ha := integral_mono_of_nonneg (μ := μ) (f := fun y => ‖f i y‖)
      (.of_forall fun y => norm_nonneg _) (integrable_const B)
      (.of_forall fun y => by simpa only [Real.norm_eq_abs] using h i y)
    simpa using ha
  rw [center, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h i z) hi)

theorem center_sq {i : I} (hf : MemLp (f i) 2 μ) :
    ∫ z, (center μ f i z)^2 ∂μ = (∫ z, (f i z)^2 ∂μ) - (∫ z, f i z ∂μ)^2 := by
  let m := ∫ z, f i z ∂μ
  have hi := hf.integrable (by norm_num)
  have hj := hf.integrable_sq
  have he (z : Ω) : (center μ f i z)^2 = f i z ^ 2 - (2*m) * f i z + m^2 := by
    change (f i z - m)^2 = _
    ring
  have hh : Integrable (fun z => f i z ^ 2 - (2*m) * f i z) μ := hj.sub (hi.const_mul _)
  simp_rw [he]
  rw [integral_add hh (integrable_const _), integral_sub hj (hi.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, m]
  ring

private theorem simplify_threshold {n t d e : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (hd : 0 < d)
    (he : 0 ≤ e) :
    e/d + √(2*t*(n*(1/d^2) + 2*(e/d))) + t/3 ≤ (2*e + √(2*t*n) + 2*d*t)/d := by
  have h : √(2*t*(n*(1/d^2) + 2*(e/d))) ≤ √(2*t*n)/d + e/d + t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hs : (√(2*t*n)/d)^2 = 2*t*n / d^2 := by rw [div_pow, Real.sq_sqrt (by positivity)]
    have hh : n*(1/d^2)* (2*t) = 2*t*n / d^2 := by ring
    nlinarith [sq_nonneg (t-e/d), show 0 ≤ √(2*t*n)/d * (e/d+t) by positivity]
  have hx : (2*e + √(2*t*n) + 2*d*t)/d = 2*(e/d) + √(2*t*n)/d + 2*t := by field_simp
  rw [hx]
  linarith


/-- For the application take B = Cq √L. Dividing the displayed threshold
by n gives twice the expected supremum plus √(2t/n) + 4Bt/n. -/
theorem concentration [Countable I] [Nonempty I] (external : Bousquet Ω I)
    (hm : ∀ i, Measurable (f i)) (hb : 0 < B) (h : ∀ i z, |f i z| ≤ B)
    (h₂ : ∀ i, ∫ z, f i z ^ 2 ∂μ ≤ 1) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    let m := ∫ x, supSum (center μ f) n x ∂iid μ n
    (iid μ n).real {x | 2*m + √(2*t*n) + 4*B*t ≤ supSum (center μ f) n x} ≤ exp (-t) := by
  let D := 2*B
  have hd : 0 < D := by unfold D; positivity
  let g (i : I) (z : Ω) := center μ f i z / D
  have hm' (i : I) : Measurable (g i) :=
    ((hm i).sub measurable_const).div_const _
  have h' (i : I) (z : Ω) : |g i z| ≤ 1 := by
    unfold g
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact norm_center h i z
  have hf (i : I) : MemLp (f i) 2 μ := MemLp.of_bound (hm i).aestronglyMeasurable B
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact h i z)
  have hz (i : I) : ∫ z, g i z ∂μ = 0 := by
    unfold g center
    rw [integral_div, integral_sub ((hf i).integrable (by norm_num)) (integrable_const _)]
    simp
  have hv (i : I) : ∫ z, g i z ^ 2 ∂μ ≤ 1 / D^2 := by
    simp only [g, div_pow]
    rw [integral_div, center_sq (hf i)]
    exact div_le_div_of_nonneg_right ((sub_le_self _ (sq_nonneg _)).trans (h₂ i)) (sq_nonneg D)
  have hp := external μ g hm' h' hz (1/D^2) (by positivity) hv n hn t ht
  have he : supSum g n = fun x => supSum (center μ f) n x / D :=
    funext (supSum_div _ n hd)
  dsimp only at hp ⊢
  rw [he, integral_div] at hp
  apply le_trans _ hp
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hi : 0 ≤ ∫ y, supSum (center μ f) n y ∂iid μ n :=
    integral_nonneg fun _ => supSum_nonneg _ _ _
  refine (simplify_threshold (by exact_mod_cast hn : (0:ℝ) < n) ht hd hi).trans ?_
  apply div_le_div_of_nonneg_right _ hd.le
  rw [show 2*D*t = 4*B*t by unfold D; ring]
  exact hx

end AHT.Empirical
