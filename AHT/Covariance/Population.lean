import AHT.External.Tropp
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Rectangular rank-one observations in population coordinates. -/
noncomputable section
open MeasureTheory InnerProductSpace ContinuousLinearMap
namespace AHT.Covariance
variable {Z E F : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    {μ : Measure Z} [IsProbabilityMeasure μ]

def observation (X : Z → E) (Y : Z → F) (z : Z) := rankOne ℝ (Y z) (X z)

def cross (μ : Measure Z) (X : Z → E) (Y : Z → F) := ∫ z, observation X Y z ∂μ

structure White (μ : Measure Z) (X : Z → E) (v : ℝ) : Prop where
  meas : StronglyMeasurable X
  bound : ∀ z, ‖X z‖^2 ≤ v
  gram : cross μ X X = 1

variable {X : Z → E} {Y : Z → F} {v : ℝ}

theorem outer_meas (hx : StronglyMeasurable X) (hy : StronglyMeasurable Y) :
    StronglyMeasurable (observation X Y) := by
  have hc : Continuous (fun p : F × E => rankOne ℝ p.1 p.2) :=
    ((rankOne ℝ (E := F) (F := E)).continuous.comp continuous_fst).clm_apply continuous_snd
  exact hc.comp_stronglyMeasurable (hy.prodMk hx)

omit [IsProbabilityMeasure μ] in
theorem White.outer_bound (h : White μ X v) (g : White μ Y v) (z) :
    ‖observation X Y z‖ ≤ v := by
  rw [observation, norm_rankOne]
  nlinarith [h.bound z, g.bound z, sq_nonneg (‖Y z‖ - ‖X z‖)]

theorem White.outer_int (h : White μ X v) (g : White μ Y v) :
    Integrable (observation X Y) μ :=
  (integrable_const v).mono' (outer_meas h.meas g.meas).aestronglyMeasurable
    (.of_forall (h.outer_bound g))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem White.bilinear (h : White μ X v) (g : White μ Y v) (x : E) (y : F) :
    inner ℝ y (cross μ X Y x) = ∫ z, inner ℝ (X z) x * inner ℝ (Y z) y ∂μ := by
  rw [cross, ContinuousLinearMap.integral_apply (h.outer_int g),
    ← integral_inner ((h.outer_int g).apply_continuousLinearMap x)]
  apply integral_congr_ae
  filter_upwards with z
  rw [observation, rankOne_apply, real_inner_smul_right, real_inner_comm y]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem White.bilinear_int (h : White μ X v) (g : White μ Y v) (x : E) (y : F) :
    Integrable (fun z => inner ℝ (X z) x * inner ℝ (Y z) y) μ := by
  have he : (fun z => inner ℝ (X z) x * inner ℝ (Y z) y) =
      (fun z => inner ℝ y (observation X Y z x)) := by
    funext z; rw [observation, rankOne_apply, real_inner_smul_right, real_inner_comm y]
  rw [he]
  exact ((h.outer_int g).apply_continuousLinearMap x).const_inner y

theorem White.isotropic (h : White μ X v) (x : E) :
    ∫ z, inner ℝ (X z) x ^ 2 ∂μ = ‖x‖^2 := by
  simp only [sq, ← h.bilinear h, h.gram, one_apply, real_inner_self_eq_norm_sq]

theorem White.adjoint (h : White μ X v) (g : White μ Y v) :
    ContinuousLinearMap.adjoint (cross μ X Y) = cross μ Y X := by
  apply ContinuousLinearMap.ext
  intro y
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right, real_inner_comm, adjoint_inner_left, h.bilinear g, g.bilinear h]
  simp [mul_comm]

theorem White.contraction (h : White μ X v) (g : White μ Y v) : ‖cross μ X Y‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let y := cross μ X Y x
  have he : 2 * inner ℝ y (cross μ X Y x) ≤ ‖x‖^2 + ‖y‖^2 := by
    rw [h.bilinear g, ← h.isotropic, ← g.isotropic, ← integral_const_mul]
    simp only [sq]
    rw [← integral_add (h.bilinear_int h x x) (g.bilinear_int g y y)]
    exact integral_mono ((h.bilinear_int g x y).const_mul 2)
      ((h.bilinear_int h x x).add (g.bilinear_int g y y)) fun z => by
        dsimp; nlinarith [sq_nonneg (inner ℝ (X z) x - inner ℝ (Y z) y)]
  change 2 * inner ℝ y y ≤ _ at he
  rw [real_inner_self_eq_norm_sq] at he
  rw [one_mul]
  exact le_of_sq_le_sq (by change ‖y‖^2 ≤ _; linarith) (norm_nonneg _)

end AHT.Covariance
