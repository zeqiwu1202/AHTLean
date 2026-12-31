import AHT.LowerBound.SobolevSum
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Real functions in the Fourier Sobolev space for p > d/2.
The parameter is the weighted complex Fourier transform. Taking the real
part allows arbitrary complex coefficients. Minimal extensions below
remove the redundancy. Hölder's inequality gives the pointwise bound. -/
noncomputable section
open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff BoundedContinuousFunction
namespace AHT.LowerBound.FourierSpace
open Bump

abbrev Coeff (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclidean d))
variable {d : ℕ} {p : ℝ} {f : Point d → ℝ}

theorem weight_mem (hp : (d:ℝ) < 2*p) :
    MemLp (weight (-p/2) : Euclidean d → ℝ) 2 volume := by
  have h : (Module.finrank ℝ (Euclidean d) : ℝ) < 2*p := by simpa [Euclidean] using hp
  have ha : Continuous (weight (-p/2) : Euclidean d → ℝ) := by
    unfold weight
    exact (show Continuous (fun x : Euclidean d => (1:ℝ) + ‖x‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  rw [memLp_two_iff_integrable_sq ha.aestronglyMeasurable]
  convert (integrable_rpow_neg_one_add_norm_sq (μ := volume) h) using 1
  funext x
  rw [weight,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

variable (hp : (d:ℝ) < 2*p)

def inverseWeight := (weight_mem hp).toLp _

def transform : Coeff d →ₗ[ℝ] Lp ℂ 1 (volume : Measure (Euclidean d)) where
  toFun F := inverseWeight hp • F
  map_add' := Lp.add_smul (inverseWeight hp)
  map_smul' c F := (Lp.smul_comm c (inverseWeight hp) F).symm

def inverse : Coeff d →ₗ[ℝ] (Euclidean d →ᵇ ℂ) :=
  ((Real.Lp.fourierTransformCLM (Euclidean d) ℂ).restrictScalars ℝ).toLinearMap.comp
    (transform hp)

def value : Coeff d →ₗ[ℝ] Point d → ℝ where
  toFun F x := (inverse hp F (-(coordinates d).symm x)).re
  map_add' F G := by
    funext x
    simp
  map_smul' c F := by
    funext x
    simp

theorem continuous_value (F : Coeff d) : Continuous (value hp F) :=
  Complex.continuous_re.comp ((inverse hp F).continuous.comp (coordinates d).symm.continuous.neg)

def constant := ‖(Real.Lp.fourierTransformCLM (Euclidean d) ℂ)‖ * ‖inverseWeight hp‖

theorem constant_nonneg : 0 ≤ constant hp := mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem embedding (F : Coeff d) (x : Point d) : |value hp F x| ≤ constant hp * ‖F‖ := by
  refine (Complex.abs_re_le_norm _).trans
    (((inverse hp F).norm_coe_le_norm _).trans ?_)
  apply ((Real.Lp.fourierTransformCLM (Euclidean d) ℂ).le_opNorm (transform hp F)).trans
  rw [constant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Lp.norm_smul_le (inverseWeight hp) F) (norm_nonneg _)

end AHT.LowerBound.FourierSpace
