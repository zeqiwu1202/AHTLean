import AHT.UpperBound.Dyadic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Integral

/-! Expected counts and Jensen's inequality under the actual product law.
No conditioning on a null event is involved. -/
open Finset MeasureTheory Filter Real
noncomputable section
namespace AHT.Dyadic
variable {Ω : Type*} (s : Set Ω) (n : ℕ)

def count (x : Fin n → Ω) : ℝ := ∑ i : Fin n, s.indicator 1 (x i)

theorem count_mem (x : Fin n → Ω) : count s n x ∈ Set.Icc 0 (n : ℝ) := by
  have h (i : Fin n) : s.indicator (1 : Ω → ℝ) (x i) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hi : x i ∈ s <;> simp [hi]
  refine ⟨sum_nonneg fun i _ => (h i).1, ?_⟩
  simpa using sum_le_sum (s := univ) (fun i _ => (h i).2)

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem count_meas (hs : MeasurableSet s) : Measurable (count s n) :=
  Finset.measurable_sum _ fun i _ => (measurable_one.indicator hs).comp (measurable_pi_apply i)

theorem expected_count (hs : MeasurableSet s) :
    ∫ x, count s n x ∂(Measure.pi fun _ => μ) = n * μ.real s := by
  let t (i : Fin n) : Set (Fin n → Ω) := (fun x => x i) ⁻¹' s
  have ht (i : Fin n) : MeasurableSet (t i) := (measurable_pi_apply i) hs
  have he (i : Fin n) : (fun x : Fin n → Ω => s.indicator (1 : Ω → ℝ) (x i)) =
      (t i).indicator 1 := by
    funext x
    by_cases h : x i ∈ s <;> simp [t, h]
  have hi (i : Fin n) : Integrable (fun x : Fin n → Ω => s.indicator (1 : Ω → ℝ) (x i))
      (Measure.pi fun _ => μ) := by
    rw [he]
    exact (integrable_const _).indicator (ht i)
  have hm (i : Fin n) :
      ∫ x : Fin n → Ω, s.indicator 1 (x i) ∂(Measure.pi fun _ => μ) = μ.real s := by
    rw [he, integral_indicator_one (ht i)]
    exact (measurePreserving_eval (fun _ => μ) i).measureReal_preimage hs.nullMeasurableSet
  unfold count
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hm]

theorem expected_count_pow (hs : MeasurableSet s) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∫ x, (count s n x)^p ∂(Measure.pi fun _ => μ) ≤ ((n:ℝ) * μ.real s)^p := by
  have hc : Continuous (fun y : ℝ => y ^ p) := Real.continuous_rpow_const (by positivity)
  have hi : Integrable (count s n) (Measure.pi fun _ => μ) := by
    refine (integrable_const (n:ℝ)).mono' (count_meas s n hs).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (count_mem s n x).1]
    exact (count_mem s n x).2
  have hg : Integrable ((fun y : ℝ => y ^ p) ∘ count s n) (Measure.pi fun _ => μ) := by
    refine (integrable_const ((n:ℝ)^p)).mono'
      (hc.measurable.comp (count_meas s n hs)).aestronglyMeasurable ?_
    filter_upwards with x
    obtain ⟨h₀, h₁⟩ := count_mem s n x
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg h₀ p)]
    exact rpow_le_rpow h₀ h₁ hp
  rw [← expected_count s n μ hs]
  exact (concaveOn_rpow hp hp').le_map_integral hc.continuousOn isClosed_Ici
    (.of_forall fun x => (count_mem s n x).1) hi hg

end AHT.Dyadic
