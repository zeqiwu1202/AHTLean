import AHT.Examples.Mollify

/-! Move the mollifier from a possibly unbounded weak derivative to the
test function. The new test converges at every point and is uniformly bounded. -/

open MeasureTheory ContinuousLinearMap Metric Real Filter Topology
open scoped Convolution
noncomputable section
namespace AHT.Examples.Weak

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]
  {f g a : V → ℝ} {M B : ℝ}

def kernel (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :
    ContDiffBump (0 : V) :=
  ⟨(1 / (n+1:ℝ))/2, 1 / (n+1:ℝ), by positivity, half_lt_self (by positivity)⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem shrinks : Tendsto (fun n => (kernel V n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem converges (μ : Measure V) [μ.IsAddHaarMeasure] (hf : Continuous f) (x : V) :
    Tendsto (Function.uncurry fun n => mollify μ (kernel V n) f)
      ((atTop : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right
    (φ := fun i : ℕ × V => kernel V i.1) (g := fun _ => f) (k := Prod.snd)
    (shrinks.comp tendsto_fst) (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
    ((hf.tendsto x).comp tendsto_snd) tendsto_snd

def dualTest (μ : Measure V) (f a : V → ℝ) (n : ℕ) :=
  mollify μ (kernel V n) (fun x => a x * exp (mollify μ (kernel V n) f x))

theorem dual_limit (μ : Measure V) [μ.IsAddHaarMeasure]
    (hf : Continuous f) (ha : Continuous a) (x : V) :
    Tendsto (fun n => dualTest μ f a n x) atTop (𝓝 (a x * exp (f x))) := by
  apply ContDiffBump.convolution_tendsto_right (φ := kernel V)
    (g := fun n y => a y * exp (mollify μ (kernel V n) f y))
    (k := fun _ => x) shrinks _ _ tendsto_const_nhds
  · exact Eventually.of_forall fun n =>
      (ha.mul (regular (μ := μ) (kernel V n) hf).continuous.rexp).aestronglyMeasurable
  exact ((ha.tendsto x).comp tendsto_snd).mul (converges μ hf x).rexp

theorem exp_bound (μ : Measure V) [μ.IsAddHaarMeasure]
    (hf : ∀ x, |f x| ≤ B) (n : ℕ) (x : V) :
    ‖exp (mollify μ (kernel V n) f x)‖ ≤ exp B := by
  rw [norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [← norm_eq_abs]; exact bound (kernel V n) hf x))

theorem test_bound (μ : Measure V) [μ.IsAddHaarMeasure]
    (hf : ∀ x, |f x| ≤ B) (ha : ∀ x, ‖a x‖ ≤ M) (n : ℕ) (x : V) :
    ‖a x * exp (mollify μ (kernel V n) f x)‖ ≤ M * exp B := by
  rw [norm_mul]
  exact mul_le_mul (ha x) (exp_bound μ hf n x) (norm_nonneg _)
    ((norm_nonneg _).trans (ha x))

theorem paired_limit (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (ha : Continuous a) (hM : ∀ x, ‖a x‖ ≤ M) (hg : Integrable g μ) :
    Tendsto (fun n => ∫ x, dualTest μ f a n x * g x ∂μ) atTop
      (𝓝 (∫ x, a x * exp (f x) * g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => M * exp B * ‖g x‖)
    ?_ (hg.norm.const_mul _) ?_ ?_
  · intro n
    exact (regular (μ := μ) (kernel V n) (ha.mul (regular (μ := μ) (kernel V n) hf).continuous.rexp)).continuous
      |>.aestronglyMeasurable |>.mul hg.aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply bound
    intro y
    rw [← norm_eq_abs]
    exact test_bound μ hb hM n y
  exact Eventually.of_forall fun x => (dual_limit μ hf ha x).mul tendsto_const_nhds

theorem direct_limit (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (ha : Integrable a μ) :
    Tendsto (fun n => ∫ x, a x * exp (mollify μ (kernel V n) f x) ∂μ)
      atTop (𝓝 (∫ x, a x * exp (f x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ * exp B)
    (fun n => ha.aestronglyMeasurable.mul (regular (μ := μ) (kernel V n) hf).continuous.rexp.aestronglyMeasurable)
    (ha.norm.mul_const _) ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (exp_bound μ hb n x) (norm_nonneg _)
  filter_upwards with x
  have hh := ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ) (φ := kernel V)
    shrinks hf x
  exact tendsto_const_nhds.mul hh.rexp

end AHT.Examples.Weak
