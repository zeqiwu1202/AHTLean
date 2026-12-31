import AHT.Examples.Spectrum
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import AHT.Common.Approximation.Depth

/-! The integral Fourier transform on L¹ ∩ L² agrees with the L²
isometry. Testing with compactly supported smooth functions avoids
selecting pointwise versions of the L² transform. -/
open FourierTransform SchwartzMap MeasureTheory Real AHT.LowerBound.Bump
open AHT.Common.Support
open scoped ContDiff
noncomputable section

namespace AHT.Common.Approximation
variable {d : ℕ} {F : Euclidean d → ℂ}

theorem fourier_continuous (h : Integrable F) : Continuous (𝓕 F) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h)]
  exact BoundedContinuousFunction.continuous _

theorem fourier_agree (h : Integrable F) (h₂ : MemLp F 2) :
    𝓕 F =ᵐ[volume] ⇑(𝓕 (h₂.toLp F) : Lp (α := Euclidean d) ℂ 2 volume) := by
  apply ae_eq_of_integral_contDiff_smul_eq (fourier_continuous h).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hc
  let G : 𝓢(Euclidean d, ℂ) := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hh : (∫ x, (𝓕 G) x • F x) = ∫ x, G x • (𝓕 F) x := by
    simpa using VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Euclidean d))
      continuous_fourierChar continuous_inner G.integrable h
  have ht := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (h₂.toLp F)) G
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at ht
  have he : ∀ (x : Euclidean d) (z : ℂ), g x • z = G x • z :=
    fun x z => (Complex.coe_smul (g x) z).symm
  simp_rw [he]
  rw [← hh,← ht]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x hx
  rw [hx]

theorem integral_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem plancherel (h : Integrable F) (h₂ : MemLp F 2) :
    Integrable (fun x => ‖𝓕 F x‖^2) ∧ (∫ x, ‖𝓕 F x‖^2) = ∫ x, ‖F x‖^2 := by
  have hf : MemLp (𝓕 F) 2 := (Lp.memLp (𝓕 (h₂.toLp F) : Lp (α := Euclidean d) ℂ 2 volume)).ae_eq (fourier_agree h h₂).symm
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf,?_⟩
  trans (∫ x, ‖(𝓕 (h₂.toLp F) : Lp (α := Euclidean d) ℂ 2 volume) x‖^2)
  · apply integral_congr_ae
    filter_upwards [fourier_agree h h₂] with x hx
    rw [hx]
  rw [integral_L2,Lp.norm_fourier_eq,← integral_L2]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x hx
  rw [hx]

def fromFreq (F : Euclidean d → ℂ) (x : Point d) :=
  (𝓕 F (-(coordinates d).symm x)).re

theorem fromFreq_continuous (h : Integrable F) : Continuous (fromFreq F) :=
  Complex.continuous_re.comp ((fourier_continuous h).comp (coordinates d).symm.continuous.neg)

theorem on_cube (h : Integrable F) (h₂ : MemLp F 2) :
    (∫ x, fromFreq F x ^ 2 ∂uniformCube d) ≤ ∫ ξ, ‖F ξ‖^2 := by
  have ha := (plancherel h h₂).1
  let g (x : Euclidean d) := ‖𝓕 F (-x)‖^2
  have hg : Integrable g := ((Measure.measurePreserving_neg volume).integrable_comp
    ha.aestronglyMeasurable).mpr ha
  have hp : MeasurePreserving (coordinates d).symm volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hi := (hp.integrable_comp hg.aestronglyMeasurable).mpr hg
  calc
    _ ≤ ∫ x, (g ∘ (coordinates d).symm) x ∂uniformCube d := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi.restrict
      exact Filter.Eventually.of_forall fun _ => sq_le_sq.mpr
        ((Complex.abs_re_le_norm _).trans (le_abs_self _))
    _ ≤ ∫ x, (g ∘ (coordinates d).symm) x :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    _ = ∫ ξ, ‖F ξ‖^2 := by
      simp only [Function.comp_apply]
      rw [hp.integral_comp (coordinates d).symm.toHomeomorph.measurableEmbedding g,
        ← (plancherel h h₂).2]
      exact integral_neg_eq_self (fun x => ‖𝓕 F x‖^2) _

end AHT.Common.Approximation
