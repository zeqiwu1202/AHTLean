import AHT.Examples.Decay

/-! Integration of the low-frequency exponential increments. -/

open MeasureTheory AHT.LowerBound Real SchwartzMap FourierTransform
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace
variable {d : ℕ} {p δ : ℝ} {F : Euclidean d → ℂ} {h : 𝓢(Euclidean d,ℂ)}

def lowRegion (d : ℕ) (δ : ℝ) := {x : Euclidean d | δ * ‖x‖ ≤ 1}

theorem low_meas (d : ℕ) (δ : ℝ) : MeasurableSet (lowRegion d δ) :=
  measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const

def cost (δ : ℝ) (F : Euclidean d → ℂ) (x : Euclidean d) := δ * ‖x‖ * ‖F x‖

def lowKernel (z : Euclidean d) (δ : ℝ) (F : Euclidean d → ℂ)
    (h : 𝓢(Euclidean d,ℂ)) (t x : Euclidean d) :=
  (h (t - δ • x) - h t) * (phase x z * F x)

def low (z : Euclidean d) (δ : ℝ) (F : Euclidean d → ℂ)
    (h : 𝓢(Euclidean d,ℂ)) (t : Euclidean d) :=
  ∫ x in lowRegion d δ, lowKernel z δ F h t x

theorem kernel_bound (E : Envelope p h) (hd : 0 < δ) (z t : Euclidean d)
    {x : Euclidean d} (hx : x ∈ lowRegion d δ) :
    ‖lowKernel z δ F h t x‖ ≤ E.v t * cost δ F x := by
  have hn : ‖δ • x‖ = δ * ‖x‖ := by rw [norm_smul,norm_eq_abs,abs_of_pos hd]
  have he := E.difference t (δ • x) (hn.trans_le hx)
  rw [lowKernel,norm_mul,norm_mul,phase_norm,one_mul,cost,← mul_assoc,← hn]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem kernel_int (E : Envelope p h) (hd : 0 < δ) (z : Euclidean d)
    (hf : AEStronglyMeasurable F volume)
    (hi : IntegrableOn (cost δ F) (lowRegion d δ) volume) :
    Integrable (Function.uncurry (lowKernel z δ F h))
      (volume.prod (volume.restrict (lowRegion d δ))) := by
  have hc : Continuous (fun a : Euclidean d × Euclidean d => h (a.1 - δ • a.2) - h a.1) :=
    (h.continuous.comp (continuous_fst.sub (continuous_const.smul continuous_snd))).sub
      (h.continuous.comp continuous_fst)
  have hm : Continuous (fun a : Euclidean d × Euclidean d => phase a.2 z) :=
    phase_continuous.comp (continuous_snd.prodMk continuous_const)
  have hs : AEStronglyMeasurable (F ∘ Prod.snd)
      ((volume : Measure (Euclidean d)).prod (volume.restrict (lowRegion d δ))) :=
    hf.restrict.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (E.integrable.mul_prod hi).mono'
    (hc.aestronglyMeasurable.mul (hm.aestronglyMeasurable.mul hs)) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Euclidean d)))).ae (ae_restrict_mem (low_meas d δ))]
    with a ha
  exact kernel_bound E hd z _ ha

theorem low_bound (E : Envelope p h) (hd : 0 < δ) (z : Euclidean d)
    (hi : IntegrableOn (cost δ F) (lowRegion d δ) volume) (t : Euclidean d) :
    ‖low z δ F h t‖ ≤ E.v t * ∫ x in lowRegion d δ, cost δ F x := by
  rw [low,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [ae_restrict_mem (low_meas d δ)] with x hx
  exact kernel_bound E hd z _ hx

def Envelope.constant (E : Envelope p h) :=
  √(∫ t, Bump.weight p t * E.v t ^ 2)

theorem low_coeff (E : Envelope p h) (hp : (d:ℝ) < 2*p) (hd : 0 < δ) (z : Euclidean d)
    (hf : AEStronglyMeasurable F volume)
    (hi : IntegrableOn (cost δ F) (lowRegion d δ) volume) :
    ∃ y : Coeff d, raw hp y =ᵐ[volume] low z δ F h ∧
      ‖y‖ ≤ E.constant * ∫ x in lowRegion d δ, cost δ F x := by
  let A := ∫ x in lowRegion d δ, cost δ F x
  have ha : 0 ≤ A := integral_nonneg fun x => by unfold cost; positivity
  have hm : AEStronglyMeasurable (low z δ F h) volume :=
    (kernel_int E hd z hf hi).integral_prod_left.aestronglyMeasurable
  have hc : Continuous (Bump.weight p : Euclidean d → ℝ) :=
    (show Continuous (fun t : Euclidean d => (1:ℝ) + ‖t‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  have hb (t) : Fourier.energy p (low z δ F h) t ≤ Bump.weight p t * E.v t ^ 2 * A ^ 2 := by
    rw [Fourier.energy,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (low_bound E hd z hi t) 2) (by positivity)
  have he : Integrable (Fourier.energy p (low z δ F h)) volume := by
    apply (E.square.mul_const (A^2)).mono' (hc.aestronglyMeasurable.mul (hm.norm.pow 2))
    filter_upwards with t
    change ‖Fourier.energy p (low z δ F h) t‖ ≤ _
    rw [norm_eq_abs,abs_of_nonneg (by unfold Fourier.energy; positivity)]
    exact hb _
  obtain ⟨y,hy,hn⟩ := encode hp hm he
  refine ⟨y,hy,le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) ha)⟩
  rw [hn,mul_pow,Envelope.constant,sq_sqrt (integral_nonneg fun t =>
    mul_nonneg (by unfold Bump.weight; positivity) (sq_nonneg _)),← integral_mul_const]
  exact integral_mono he (E.square.mul_const _) hb

end AHT.Examples.Spectrum
