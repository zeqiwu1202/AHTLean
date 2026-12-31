import AHT.Examples.Weak.Restriction

/-! At order p ≥ 2 the coordinate and mixed second derivatives are
also in L². The weak sign restrictions then concern these derivatives
alone. -/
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
  {L : Y →L[ℝ] Point d} {u w : Y}

theorem symbol_energy (hp : 1 ≤ p) (h : MemLp F 2)
    (hE : Integrable (Fourier.energy p F)) (i : Fin d) :
    Integrable (Fourier.energy (p-1) (symbol 1 i F)) := by
  have hm := (symbol_L2 hp h hE i).aestronglyMeasurable
  have hw : Continuous (fun ξ : Euclidean d => (1+‖ξ‖^2)^(p-1)) :=
    (show Continuous (fun ξ : Euclidean d => (1:ℝ)+‖ξ‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  refine (hE.const_mul ((2*π)^2)).mono_nonneg
    (hw.aestronglyMeasurable.mul (hm.norm.pow 2)) (.of_forall fun _ => by unfold Fourier.energy; positivity) ?_
  filter_upwards with ξ
  have ht := symbol_bound (F := F) 1 i ξ
  simp only [Fourier.energy]
  simp only [pow_one] at ht
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (show 0 ≤ (1+‖ξ‖^2)^(p-1) by positivity)).trans
  have he : (1+‖ξ‖^2)^p = (1+‖ξ‖^2)^(p-1)*(1+‖ξ‖^2) := by
    rw [← Real.rpow_add_one (by positivity),sub_add_cancel]
  rw [he]
  nlinarith only [show 0 ≤ (2*π)^2*(1+‖ξ‖^2)^(p-1)*‖F ξ‖^2 by positivity]

theorem h2 (hp : (d:ℝ) < 2*p) (hp' : 2 ≤ p) (y : Coeff d)
    (i j : Fin d) (hL : MeasurePreserving L ν volume)
    (hu : L u = coordinates d (basis i)) (hw : L w = coordinates d (basis j)) :
    ∃ G H : Lp ℝ 2 ν, Weak ν Set.univ u (value hp y ∘ L) G ∧
    Weak ν Set.univ w G H := by
  have h := Spectrum.raw_sq hp y
  have he := Spectrum.energy_integrable hp y
  have h1p : 1 ≤ p := by linarith
  have hi := symbol_L2 h1p h he i
  have hj := symbol_L2 (by linarith : 1 ≤ p-1) hi (symbol_energy h1p h he i) j
  have h₀ := physical_ae ((preserving d).comp hL) h (Spectrum.raw_integrable hp y)
  exact ⟨_,_,(graph h i hi hL hu).congr (ae_restrict_of_ae h₀) .rfl,graph hi j hj hL hw⟩

end AHT.Examples.Weak
