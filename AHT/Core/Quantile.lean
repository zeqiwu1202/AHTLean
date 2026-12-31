import AHT.Core.Testing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! NPQIV model. We realize the moment as a W-measurable element of
L² on the original space. Thus versions equal a.s. represent one point. -/
open MeasureTheory Filter
noncomputable section
namespace AHT

structure Design (H X W Z : Type*) [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] where
  τ : ℝ
  level : τ ∈ Set.Ioo (0 : ℝ) 1
  Y : Z → ℝ
  x : Z → X
  w : Z → W
  eval : H → X → ℝ
  Y_meas : Measurable Y
  x_meas : Measurable x
  w_meas : Measurable w
  eval_meas : ∀ h, Measurable (eval h)

namespace Design
variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] (D : Design H X W Z)

abbrev info := MeasurableSpace.comap D.w ‹MeasurableSpace W›
theorem info_le : D.info ≤ ‹MeasurableSpace Z› := D.w_meas.comap_le

def below (h : H) := {z | D.Y z ≤ D.eval h (D.x z)}
def score (h : H) (z : Z) := (D.below h).indicator (fun _ => (1 : ℝ)) z - D.τ
def disturbance (h : H) (z : Z) := D.Y z - D.eval h (D.x z)

theorem model_eq (h : H) (z : Z) : D.Y z = D.eval h (D.x z) + D.disturbance h z :=
  (add_sub_cancel _ _).symm

theorem score_disturbance (h : H) : D.score h =
    fun z => {t | D.disturbance h t ≤ 0}.indicator (fun _ => (1 : ℝ)) z - D.τ := by
  simp only [disturbance, sub_nonpos]
  rfl

theorem below_meas (h : H) : MeasurableSet (D.below h) :=
  measurableSet_le D.Y_meas ((D.eval_meas h).comp D.x_meas)

theorem score_meas (h : H) : Measurable (D.score h) :=
  (measurable_const.indicator (D.below_meas h)).sub measurable_const

theorem score_range (h : H) (z : Z) : D.score h z ∈ Set.Icc (-D.τ) (1 - D.τ) := by
  by_cases hz : z ∈ D.below h <;> simp [score, hz]

theorem score_bound (h : H) (z : Z) : |D.score h z| ≤ 1 := by
  obtain ⟨ha, hb⟩ := D.score_range h z
  obtain ⟨h₀, h₁⟩ := D.level
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable (μ : Measure Z) [IsProbabilityMeasure μ]

theorem score_mem (h : H) : MemLp (D.score h) 2 μ :=
  memLp_of_bounded (.of_forall (D.score_range h)) (D.score_meas h).aestronglyMeasurable _

def moment (h : H) : Lp ℝ 2 μ :=
  ((D.score_mem μ h).condExp (m := D.info)).toLp _

theorem moment_ae (h : H) : ⇑(D.moment μ h) =ᵐ[μ] μ[D.score h | D.info] :=
  MemLp.coeFn_toLp _

theorem moment_zero_iff (h : H) :
    D.moment μ h = 0 ↔ μ[D.score h | D.info] =ᵐ[μ] 0 := by
  constructor
  · intro hz
    have he := D.moment_ae μ h
    rw [hz] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  · intro hz
    exact Lp.ext (((D.moment_ae μ h).trans hz).trans (Lp.coeFn_zero ℝ 2 μ).symm)

theorem structural_iff (C : Classes H) (h : H) :
    h ∈ C.identified (D.moment μ) ↔ h ∈ C.full ∧
      μ[(fun z => {t | D.disturbance h t ≤ 0}.indicator (fun _ => (1 : ℝ)) z - D.τ)
        | D.info] =ᵐ[μ] 0 := by
  rw [← D.score_disturbance, ← D.moment_zero_iff]
  rfl

def admissible (C : Classes H) (regular : ProbabilityMeasure Z → Prop) :=
  {p : ProbabilityMeasure Z // regular p ∧ (C.identified (D.moment (p : Measure Z))).Nonempty}

def problem (C : Classes H) (regular : ProbabilityMeasure Z → Prop) :
    Problem (D.admissible C regular) Z :=
  Problem.ofMoments C (fun p => Lp ℝ 2 (p.val : Measure Z)) Subtype.val
    (fun p => D.moment (p.val : Measure Z))

end Design
end AHT
