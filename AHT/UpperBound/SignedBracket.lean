import AHT.Power.NestedBrackets
import AHT.External.Empirical

/-! B.7, transport of pointwise brackets through signed, weighted
quantile scores. The sign may vary across sample points. -/
open MeasureTheory Set Real
noncomputable section
namespace AHT.Empirical
open Power

structure Signed (Ω X : Type*) [MeasurableSpace Ω] [MeasurableSpace X] where
  x : Ω → X
  y : Ω → ℝ
  a : Ω → ℝ
  τ : ℝ
  mx : Measurable x
  my : Measurable y
  ma : Measurable a
  bounded : ∀ z, |a z| ≤ 1
  level : τ ∈ Icc (0:ℝ) 1

namespace Signed
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (A : Signed Ω X)

def score (f : X → ℝ) (z : Ω) :=
  A.a z * ((if A.y z ≤ f (A.x z) then 1 else 0) - A.τ)

def strip (b : Bracket X) := {z | b.lo (A.x z) < A.y z ∧ A.y z ≤ b.hi (A.x z)}

def lower (b : Bracket X) (z : Ω) := min (A.score b.lo z) (A.score b.hi z)
def upper (b : Bracket X) (z : Ω) := max (A.score b.lo z) (A.score b.hi z)

theorem meas {f : X → ℝ} (hm : Measurable f) : Measurable (A.score f) :=
  A.ma.mul ((Measurable.ite (measurableSet_le A.my (hm.comp A.mx))
    measurable_const measurable_const).sub measurable_const)

theorem score_abs (f : X → ℝ) (z : Ω) : |A.score f z| ≤ 1 := by
  rw [score, abs_mul]
  apply mul_le_one₀ (A.bounded z) (abs_nonneg _)
  obtain ⟨h₀,h₁⟩ := A.level
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem strip_meas (b : Bracket X) : MeasurableSet (A.strip b) :=
  (measurableSet_lt (b.lo_meas.comp A.mx) A.my).inter
    (measurableSet_le A.my (b.hi_meas.comp A.mx))

theorem low_meas (b : Bracket X) : Measurable (A.lower b) :=
  (A.meas b.lo_meas).min (A.meas b.hi_meas)
theorem up_meas (b : Bracket X) : Measurable (A.upper b) :=
  (A.meas b.lo_meas).max (A.meas b.hi_meas)
theorem ordered (b : Bracket X) (z : Ω) : A.lower b z ≤ A.upper b z :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem contains {f : X → ℝ} {b : Bracket X} (hf : b.Contains f) (z : Ω) :
    A.score f z ∈ Icc (A.lower b z) (A.upper b z) := by
  by_cases h : A.y z ≤ f (A.x z)
  · have he : A.score f z = A.score b.hi z := by simp [score, h, h.trans (hf.2 _)]
    rw [he]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have hn := not_le.mpr (lt_of_le_of_lt (hf.1 _) (not_le.mp h))
    have he : A.score f z = A.score b.lo z := by simp [score, h, hn]
    rw [he]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

theorem width (b : Bracket X) (ho : b.lo ≤ b.hi) (z : Ω) :
    A.upper b z - A.lower b z = (A.strip b).indicator (fun w => |A.a w|) z := by
  rw [upper, lower, max_sub_min_eq_abs]
  by_cases h : A.y z ≤ b.lo (A.x z)
  · have hi := h.trans (ho _)
    simp [strip, score, h, hi, not_lt.mpr h]
  · by_cases hi : A.y z ≤ b.hi (A.x z)
    · simp only [score, h, hi, if_false, if_true, strip, mem_setOf_eq, not_le.mp h,
        and_self, indicator_of_mem]
      congr 1
      ring
    · simp [strip, score, h, hi]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem width_moment (b : Bracket X) (ho : b.lo ≤ b.hi) {p : ℝ} (hp : 0 < p) :
    Integrable (fun z => (A.upper b z - A.lower b z)^p) μ ∧
    (∫ z, (A.upper b z - A.lower b z)^p ∂μ) ≤ μ.real (A.strip b) := by
  have he (z : Ω) : (A.upper b z - A.lower b z)^p ≤ (A.strip b).indicator 1 z := by
    rw [A.width b ho]
    by_cases hz : z ∈ A.strip b
    · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply]
      exact rpow_le_one (abs_nonneg _) (A.bounded z) hp.le
    · simp [hz, Real.zero_rpow hp.ne']
  have hi : Integrable ((A.strip b).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (A.strip_meas b)
  have hI : Integrable (fun z => (A.upper b z - A.lower b z)^p) μ := by
    refine hi.mono' (((A.up_meas b).sub (A.low_meas b)).pow_const p).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (A.ordered b z)) p)]
    exact he z
  exact ⟨hI, (integral_mono hI hi he).trans_eq (integral_indicator_one (A.strip_meas b))⟩

end Signed
end AHT.Empirical
