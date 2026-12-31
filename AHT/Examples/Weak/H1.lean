import AHT.Examples.Weak.Closure
import AHT.Examples.Weak.Multiplier

/-! Square-integrable weak derivatives of full-space Bessel
functions and their continuous representatives on the paper's class. -/
open FourierTransform MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Approximation Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace
open Filter
noncomputable section
namespace AHT.Examples.Weak
open Slutsky FourierSpace

variable {d : ℕ} {F : Euclidean d → ℂ} {p : ℝ}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [ν.IsAddHaarMeasure]
  {L : Y →L[ℝ] Point d} {u : Y}

theorem graph (h : MemLp F 2) (i : Fin d) (hs : MemLp (symbol 1 i F) 2)
    (hL : MeasurePreserving L ν volume) (hu : L u = coordinates d (basis i)) :
    let T := (preserving d).comp hL
    Weak ν Set.univ u (physical T (h.toLp F)) (physical T (hs.toLp _)) := by
  let T := (preserving d).comp hL
  have ht := physical_cont T
  apply closed ((ht.tendsto _).comp (cut_limit h)) ((ht.tendsto _).comp (cut_limit hs))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm := low_moments (show (0:ℝ) < n by positivity) h
  have hd := (AHT.Common.Approximation.smooth hm).comp L.contDiff
  have h₁ : ContDiff ℝ 1 (fromFreq (low n F) ∘ L) :=
    hd.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  have hw : Weak ν Set.univ u (fromFreq (low n F) ∘ L)
      (fromFreq (low n (symbol 1 i F)) ∘ L) := by
    rw [← low_derivative h i hu hn]
    exact smooth h₁
  apply hw.congr
  · exact ae_restrict_of_ae (physical_low_ae T h n).symm
  exact ae_restrict_of_ae (physical_low_ae T hs n).symm

theorem h1 (hp : 1 ≤ p) (h : MemLp F 2)
    (hE : Integrable (Fourier.energy p F)) (i : Fin d)
    (hL : MeasurePreserving L ν volume) (hu : L u = coordinates d (basis i)) :
    ∃ G : Lp ℝ 2 ν, Weak ν Set.univ u
      (physical ((preserving d).comp hL) (h.toLp F)) G :=
  ⟨_,graph h i (symbol_L2 hp h hE i) hL hu⟩

theorem extension (hp : (d:ℝ) < 2*p) (hp' : 1 ≤ p) (y : Coeff d)
    (i : Fin d) (hL : MeasurePreserving L ν volume) (hu : L u = coordinates d (basis i)) :
    MemLp (value hp y ∘ L) 2 ν ∧
    ∃ G : Lp ℝ 2 ν, Weak ν Set.univ u (value hp y ∘ L) G := by
  have h := Spectrum.raw_sq hp y
  have he := Spectrum.energy_integrable hp y
  let T := (preserving d).comp hL
  have h₁ : ⇑(physical T (h.toLp _)) =ᵐ[ν] (value hp y ∘ L) :=
    physical_ae T h (Spectrum.raw_integrable hp y)
  obtain ⟨G,hG⟩ := h1 hp' h he i hL hu
  exact ⟨(Lp.memLp _).ae_eq h₁,G,hG.congr (ae_restrict_of_ae h₁) .rfl⟩

theorem axis_coordinates (i : Fin d) : Shape.axis i = coordinates d (basis i) := by
  ext j
  simp [Shape.axis,coordinates,basis,Pi.single_apply]

theorem coordinate (hp : (d:ℝ) < 2*p) (hp' : 1 ≤ p) (y : Coeff d) (i : Fin d) :
    MemLp (value hp y) 2 volume ∧
    ∃ G : Lp ℝ 2 (volume : Measure (Point d)),
      Weak volume Set.univ (Shape.axis i) (value hp y) G := by
  have hL : MeasurePreserving (ContinuousLinearMap.id ℝ (Point d)) volume volume :=
    MeasurePreserving.id _
  have h := extension hp hp' y i hL (u := Shape.axis i) (axis_coordinates i)
  exact h

end AHT.Examples.Weak
