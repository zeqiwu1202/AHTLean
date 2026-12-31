import AHT.Common.Channel
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Conditional mixing weights when the two joint covariate laws differ. -/
noncomputable section
open MeasureTheory Filter
namespace AHT.Common

variable {E : Type*} [MeasurableSpace E] (μ ν : Measure E)

def posterior (x : E) := min (μ.rnDeriv (μ + ν) x).toReal 1

theorem posterior_meas : Measurable (posterior μ ν) :=
  (μ.measurable_rnDeriv (μ+ν)).ennreal_toReal.min measurable_const

theorem posterior_mem (x : E) : posterior μ ν x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min ENNReal.toReal_nonneg zero_le_one,min_le_right ..⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem posterior_mul (f : E → ℝ) :
    ∫ x, posterior μ ν x * f x ∂(μ + ν) = ∫ x, f x ∂μ := by
  have hl : μ ≤ μ + ν := fun s => by rw [Measure.add_apply]; exact self_le_add_right _ _
  refine Eq.trans ?_ (integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hl))
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le hl] with x hx
  have hb : (μ.rnDeriv (μ + ν) x).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one
  rw [posterior,min_eq_left hb]

theorem posterior_integral {f g : E → ℝ} (hf : Integrable f (μ+ν)) (hg : Integrable g (μ+ν)) :
    (∫ x, posterior μ ν x * f x + (1-posterior μ ν x)*g x ∂(μ+ν)) =
      (∫ x, f x ∂μ) + ∫ x, g x ∂ν := by
  have hi : Integrable (fun x => posterior μ ν x * (f x - g x)) (μ+ν) := by
    refine (hf.sub hg).mono ((posterior_meas μ ν).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)) ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs,Pi.sub_apply,abs_mul,abs_of_nonneg (posterior_mem μ ν x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (posterior_mem μ ν x).2
  have he (x : E) : posterior μ ν x * f x + (1-posterior μ ν x)*g x =
      posterior μ ν x * (f x - g x) + g x := by ring
  simp_rw [he]
  rw [integral_add hi hg,posterior_mul μ ν (fun x => f x - g x),
    integral_sub hf.left_of_add_measure hg.left_of_add_measure,
    integral_add_measure hg.left_of_add_measure hg.right_of_add_measure]
  ring

end AHT.Common
