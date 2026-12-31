import AHT.Power.Dictionary

/-!
# Instantiating the selected coordinates from the original moment model

The retained space consists of linear combinations of the whitened
dictionary, with the retained coefficients given by T. Its image in L²
is automatically contained in the augmented space when AᵀAT = T.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks Spectral
open scoped RealInnerProductSpace

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
  {H : Classes I} {j k r : ℕ} {C Λ C₁ c b₀ w B : ℝ}

def Dictionary.retained (T : Dictionary D μ k C) (R : Vec r →ₗ[ℝ] Vec k) :=
  LinearMap.range (T.synthesis.comp R)

instance retainedProjection (T : Dictionary D μ k C) (R : Vec r →ₗ[ℝ] Vec k) :
    (T.retained R).HasOrthogonalProjection := by
  unfold Dictionary.retained
  infer_instance

structure Geometry (D : Design I X W Z) (μ : Measure Z) [IsProbabilityMeasure μ]
    (H : Classes I) (j : ℕ) (Λ C C₁ c b₀ w : ℝ) where
  k : ℕ
  r : ℕ
  T : Dictionary D μ k C
  R : Vec r →ₗ[ℝ] Vec k
  A : Vec j →ₗᵢ[ℝ] Vec k
  dim : k ≤ Λ*j
  enough : b₀ * j ≤ r
  kept : ∀ x, A (analysisMap A (R x)) = R x
  approximation : ∀ i ∈ H.restricted, c * ‖D.moment μ i‖ - C₁ * (r:ℝ) ^ (-w) ≤
    ‖(T.retained R).starProjection (D.moment μ i)‖

namespace Geometry

variable (Y : Geometry D μ H j Λ C C₁ c b₀ w)

def instrument := rowInstrument Y.A Y.T.b

def coordinates : Coordinates D μ H (D.moment μ) j Λ C C₁ c b₀ w where
  k := Y.k
  b := Y.T.b
  A := Y.A
  U := Y.T.isometry.comp Y.A
  V := Y.T.retained Y.R
  hasProjection := inferInstance
  r := Y.r
  k_bound := Y.dim
  b_meas := Y.T.meas
  b_bound := Y.T.bound
  b_white := Y.T.white
  dual i _ v := Y.T.dual (Y.A v) i
  inclusion := Bridge.synthesis_inclusion Y.T.synthesis Y.R (analysisMap Y.A).toLinearMap
    Y.A.toLinearMap Y.kept
  retained := Y.enough
  approximation := Y.approximation

theorem instrument_meas : StronglyMeasurable Y.instrument := row_meas Y.A Y.T.meas

theorem bound (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) :
    ∀ y, ‖Y.instrument y‖ ≤ C*√Λ*√j :=
  row_bound Y.A hC hΛ Y.dim Y.T.bound

theorem white (v : Vec j) :
    (∫ z, ⟪v,Y.instrument (D.w z)⟫^2 ∂μ) = ‖v‖^2 :=
  row_isometry D Y.A Y.T.white v

theorem signal (F : D.ConditionalDensity μ B)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (h₁ : 0 ≤ C₁) (hc : 0 < c) (hb : 0 < b₀)
    {M δ : ℝ} (hd : 0 < δ) (hw : 0 < w) (hj : δ ^ (-(1/w)) ≤ j)
    (halt : M * δ / c ≤ H.separation (D.moment μ)) {i : I} (hi : i ∈ H.restricted) :
    (M - C₁*b₀^(-w))*δ ≤ ‖projected F Y.instrument (D.eval i)‖ := by
  have hinst := selected_instruments D Y.instrument_meas (Y.bound hC hΛ) Y.white
  haveI := Y.coordinates.hasProjection
  refine selected_separation F H (D.moment μ) hinst Y.coordinates.U ?_
    Y.coordinates.inclusion hd hw hc hb h₁ hj Y.coordinates.retained
    Y.coordinates.approximation halt hi
  intro i' _ v
  simp_rw [instrument,rowInstrument,analysisMap,ContinuousLinearMap.adjoint_inner_right]
  exact Y.T.dual (Y.A v) i'

end Geometry
end
end AHT.Power
