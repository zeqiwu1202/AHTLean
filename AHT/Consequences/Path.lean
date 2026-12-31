import AHT.Consequences.Secant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Local departures along arbitrary L² directions -/

namespace AHT.Consequences.Drift
noncomputable section

open MeasureTheory Filter Set Topology

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} {B : ℝ}

def line (D : Design H X W Z) (h : H) (Δ : Lp ℝ 2 (μ.map D.x)) : Design ℝ X W Z where
  τ := D.τ
  level := D.level
  Y := D.Y
  x := D.x
  w := D.w
  eval t x := D.eval h x + t * Δ x
  Y_meas := D.Y_meas
  x_meas := D.x_meas
  w_meas := D.w_meas
  eval_meas _ := (D.eval_meas _).add (measurable_const.mul (Lp.stronglyMeasurable Δ).measurable)

variable (F : D.ConditionalDensity μ B) (h : H) (Δ : Lp ℝ 2 (μ.map D.x))

def density : (line D h Δ).ConditionalDensity μ B :=
  ⟨F.f,F.measurable,F.bounds,F.integrable,F.mass,F.conditional⟩

def atSolution (z : Z) := F.f (D.x z,D.w z,D.eval h (D.x z))

def avg (t : ℝ) (z : Z) := (density F h Δ).secant 0 t (D.x z) (D.w z)

theorem avg_eq (t : ℝ) (z : Z) :
    avg F h Δ t z =
      ∫ s in (0:ℝ)..1, F.f (D.x z,D.w z,D.eval h (D.x z) + s * (t * Δ (D.x z))) := by
  simp only [avg,Design.ConditionalDensity.secant,line,density,zero_mul,add_zero,add_sub_cancel_left]

theorem avg_zero (z : Z) : avg F h Δ 0 z = atSolution F h z := by
  simp [avg_eq,atSolution]

theorem avg_measurable (t : ℝ) : Measurable (avg F h Δ t) :=
  ((density F h Δ).secant_measurable 0 t).comp (D.x_meas.prodMk D.w_meas)

theorem avg_bound (t : ℝ) (z : Z) : avg F h Δ t z ∈ Icc (0:ℝ) B :=
  (density F h Δ).secant_bounds 0 t _ _

def Regular := ∀ᵐ z ∂μ,
  ContinuousAt (fun y => F.f (D.x z,D.w z,y)) (D.eval h (D.x z))

theorem avg_continuous (hc : Regular F h) :
    ∀ᵐ z ∂μ, ContinuousAt (fun t => avg F h Δ t z) 0 := by
  filter_upwards [hc] with z hz
  rw [ContinuousAt,avg_zero]
  simp_rw [avg_eq,intervalIntegral.integral_of_le zero_le_one]
  let a := D.eval h (D.x z)
  let f := fun t s => F.f (D.x z,D.w z,a + s * (t * Δ (D.x z)))
  have hm (t) : Measurable (f t) := F.measurable.comp (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.add (measurable_id.mul measurable_const))))
  have hb (t s) : ‖f t s‖ ≤ B := by
    have h' := F.bounds (D.x z) (D.w z) (a + s * (t * Δ (D.x z)))
    rw [Real.norm_eq_abs,abs_of_nonneg h'.1]
    exact h'.2
  have ht (s : ℝ) : Tendsto (fun t => f t s) (𝓝 0) (𝓝 (atSolution F h z)) := by
    apply hz.tendsto.comp (f := fun t : ℝ => a + s * (t * Δ (D.x z)))
    have hv : Continuous (fun t : ℝ => a + s * (t * Δ (D.x z))) := by fun_prop
    simpa only [zero_mul,mul_zero,add_zero] using hv.tendsto 0
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (l := 𝓝 0) (F := f)
    (f := fun _ => atSolution F h z) (fun _ => B)
    (.of_forall fun t => (hm t).aestronglyMeasurable)
    (.of_forall fun t => .of_forall (hb t)) (integrable_const _) (.of_forall ht)
  simpa [Real.volume_real_Ioc] using hi

end
end AHT.Consequences.Drift
