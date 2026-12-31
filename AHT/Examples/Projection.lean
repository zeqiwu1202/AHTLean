import AHT.Examples.WeightedAverage

/-! Averaging a structural representative in the omitted coordinates,
proved by absolute integrability and Fourier inversion. -/

open MeasureTheory AHT.LowerBound
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace
variable {m n d : ℕ} {p r : ℝ}

theorem integral_congr {F G : Euclidean d → ℂ} (h : F =ᵐ[volume] G) (x : Euclidean d) :
    integral F x = integral G x := by
  unfold integral
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

namespace Kernel

variable (w : Kernel r)

theorem average_phase {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} [SFinite μ] {F : A → ℂ} (hf : Integrable F μ)
    {u : A → Euclidean n} (hu : Continuous u) :
    (∫ t : Euclidean n, w.euclidean n t * (∫ z, phase (u z) t * F z ∂μ).re) =
      (∫ z, F z * w.symbol n (u z) ∂μ).re := by
  let k (t : Euclidean n) (z : A) := phase (u z) t * ((w.euclidean n t : ℂ) * F z)
  have hi : Integrable (Function.uncurry k) (volume.prod μ) := by
    have h : Continuous (fun a : Euclidean n × A => phase (u a.2) a.1) :=
      phase_continuous.comp ((hu.comp continuous_snd).prodMk continuous_fst)
    exact ((w.euclidean_int n).ofReal.mul_prod hf).bdd_mul h.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (phase_norm _ _).le)
  have hh : (∫ t, (∫ z, k t z ∂μ).re) = (∫ z, (∫ t, k t z) ∂μ).re := by
    have he := Complex.reCLM.integral_comp_comm hi.integral_prod_left
    exact he.trans (congrArg Complex.re (integral_integral_swap (f := k) hi))
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    have he : (∫ z, k t z ∂μ) =
        (w.euclidean n t : ℂ) * ∫ z, phase (u z) t * F z ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      exact mul_left_comm _ _ _
    rw [he,Complex.re_ofReal_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [symbol,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold k
  ring

theorem projection_formula {F : Euclidean m × Euclidean n → ℂ}
    (hF : Integrable F (volume.prod volume)) (x : Euclidean m) :
    (∫ t : Euclidean n, w.euclidean n t *
      (∫ z, (phase z.1 x * phase z.2 t) * F z ∂volume.prod volume).re) =
      integral (w.projected F) x := by
  have hc : Continuous (fun z : Euclidean m × Euclidean n => phase z.1 x) :=
    phase_continuous.comp (continuous_fst.prodMk continuous_const)
  have hi := hF.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall
    fun z => (phase_norm z.1 x).le)
  have hj := w.projection_integrable hi
  have he := w.average_phase hi continuous_snd
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    congr 2
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [integral_prod _ hj,integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  simp only [projected,← integral_const_mul,mul_assoc]

theorem evaluate (e : Axes m n d) (hp : (d:ℝ) < 2*p) (hm : (m:ℝ) < 2*p)
    (y : Coeff d) (z : Coeff m) (he : raw hm z =ᵐ[volume] w.projected (raw hp y ∘ assemble e))
    (x : Point m) :
    (∫ t : Point n, w.density n t * value hp y (rearrange e (x,t))) = value hm z x := by
  rw [← coord_integral_eq,inversion hm,integral_congr he,
    ← w.projection_formula (rearranged_energy e hp y).1]
  apply integral_congr_ae
  filter_upwards with t
  rw [inversion hp,integral,
    ← (assemble_volume e).integral_comp (assemble e).measurableEmbedding]
  change w.euclidean n t *
    (∫ ξ, phase (assemble e ξ) (assemble e ((coordinates m).symm x,t)) *
      raw hp y (assemble e ξ) ∂volume.prod volume).re = _
  simp only [assemble_phase,Function.comp_apply]

end Kernel
end AHT.Examples.Spectrum
