import AHT.Examples.Weak.PlancherelLimit

/-! The weak derivative graph is closed for simultaneous L²
convergence of functions and derivatives. -/
open FourierTransform MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Approximation Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace
open Filter
noncomputable section
namespace AHT.Examples.Weak
open Slutsky FourierSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem test_limit {f : ℕ → Lp ℝ 2 ν} {g : Lp ℝ 2 ν} {a : Y → ℝ}
    (hf : Tendsto f atTop (𝓝 g)) (ha : MemLp a 2 ν) :
    Tendsto (fun n => ∫ y, a y * f n y ∂ν) atTop (𝓝 (∫ y, a y * g y ∂ν)) := by
  have he (u : Lp ℝ 2 ν) : ⟪u,ha.toLp a⟫ = ∫ y, a y * u y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with y hy
    rw [Real.inner_apply,hy,mul_comm]
  simpa only [he] using hf.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ha.toLp a))

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts ν]

theorem closed {f g : ℕ → Lp ℝ 2 ν} {F G : Lp ℝ 2 ν} {u : Y}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hw : ∀ᶠ n in atTop, Weak ν Set.univ u (f n) (g n)) :
    Weak ν Set.univ u F G := by
  intro a ha hc hs
  have hi : MemLp a 2 ν := ha.continuous.memLp_of_hasCompactSupport hc
  have hj : MemLp (derivative a u) 2 ν :=
    (cont ha u).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ u)
  rw [Measure.restrict_univ]
  refine ⟨hi.integrable_mul (Lp.memLp _),hj.integrable_mul (Lp.memLp _),
    tendsto_nhds_unique_of_eventuallyEq (test_limit hg hi) (test_limit hf hj).neg ?_⟩
  filter_upwards [hw] with n hn
  exact ibp hn ha hc hs

end AHT.Examples.Weak
