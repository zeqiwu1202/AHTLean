import AHT.Common.Approximation.Representation
import AHT.Examples.ShapeClass

/-! L² convergence of truncated Fourier coefficients and their
real inverse transforms after a volume-preserving change of variables. -/
open FourierTransform MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Approximation Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace
open Filter
noncomputable section
namespace AHT.Examples.Weak
open Slutsky FourierSpace

variable {d : ℕ} {F : Euclidean d → ℂ}

def truncated (h : MemLp F 2) (n : ℕ) : Coeff d :=
  (h.indicator (s := closedBall 0 (n:ℝ)) measurableSet_closedBall).toLp (low n F)

theorem cut_ae (h : MemLp F 2) (n : ℕ) : ⇑(truncated h n) =ᵐ[volume] low n F :=
  (h.indicator (s := closedBall 0 (n:ℝ)) measurableSet_closedBall).coeFn_toLp

theorem cut_limit (h : MemLp F 2) :
    Tendsto (truncated h) atTop (𝓝 (h.toLp F)) := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have ht : Tendsto (fun n : ℕ => ∫ x, ‖low n F x - F x‖^2) atTop (𝓝 0) := by
    rw [← integral_zero (α := Euclidean d) (G := ℝ) (μ := volume)]
    apply tendsto_integral_of_dominated_convergence _ _ hi
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ closedBall 0 (n:ℝ)
      · simp [low,hx]
      simp [low,hx]
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop ‖x‖)] with n hn
      simp [low,mem_closedBall_zero_iff.mpr hn]
    intro n
    exact (((finite_band n h).aestronglyMeasurable.sub h.aestronglyMeasurable).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (show Tendsto (fun n : ℕ => √(∫ x, ‖low n F x - F x‖^2)) atTop (𝓝 0) from
    by simpa using ht.sqrt).congr' (.of_forall fun n => ?_)
  dsimp only
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),← integral_L2]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (truncated h n) (h.toLp F),cut_ae h n,h.coeFn_toLp]
    with x hx h₁ h₂
  rw [hx,Pi.sub_apply,h₁,h₂]

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {τ : Y → Euclidean d}

def physical (hτ : MeasurePreserving τ ν volume) (A : Coeff d) : Lp ℝ 2 ν :=
  Complex.reCLM.compLp (Lp.compMeasurePreserving τ hτ (𝓕 A : Coeff d))

theorem physical_cont (hτ : MeasurePreserving τ ν volume) :
    Continuous (physical hτ) :=
  (Complex.reCLM.compLpL 2 ν).continuous.comp
    ((Lp.compMeasurePreservingₗᵢ ℝ τ hτ).continuous.comp
      (Lp.fourierTransformₗᵢ (Euclidean d) ℂ).continuous)

theorem physical_ae (hτ : MeasurePreserving τ ν volume) (h : MemLp F 2) (hi : Integrable F) :
    ⇑(physical hτ (h.toLp F)) =ᵐ[ν] fun x => (𝓕 F (τ x)).re := by
  let G : Coeff d := 𝓕 (h.toLp F)
  filter_upwards [Complex.reCLM.coeFn_compLp (Lp.compMeasurePreserving _ hτ G),
    Lp.coeFn_compMeasurePreserving G hτ,hτ.quasiMeasurePreserving.ae (fourier_agree hi h)]
    with x hx hy hz
  exact hx.trans (by rw [hy,Function.comp_apply]; exact congrArg Complex.re hz.symm)

theorem physical_low_ae (hτ : MeasurePreserving τ ν volume) (h : MemLp F 2) (n : ℕ) :
    ⇑(physical hτ (truncated h n)) =ᵐ[ν] fun x => (𝓕 (low n F) (τ x)).re :=
  physical_ae hτ (h.indicator measurableSet_closedBall) (finite_band n h)

end AHT.Examples.Weak
