import AHT.Power.FeatureTrace
import AHT.Power.Terminal

/-!
# Directional variance of a short quantile increment

Condition on the state to factor the squared instrument direction out
of the integral of a strip indicator. This is the small variance bound
used both for scalar increments and for canonical kernels.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {X S E : Type*} [MeasurableSpace X] [MeasurableSpace S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ν : Measure S} [IsProbabilityMeasure ν] {K : Kernel S ℝ} [IsMarkovKernel K]
  {w : S → E} {a : S → X} {φ ψ : X → ℝ} {G F τ ε : ℝ}

def raw (w : S → E) (a : S → X) (τ : ℝ) (φ : X → ℝ) (z : S × ℝ) :=
  quantile τ (φ (a z.1)) z.2 • w z.1

omit [CompleteSpace E] [IsProbabilityMeasure ν] in
theorem Instruments.raw_meas (hw : Instruments ν w) (ha : Measurable a)
    (τ : ℝ) (hφ : Measurable φ) : StronglyMeasurable (raw w a τ φ) := by
  have hq : Measurable fun z : S × ℝ => quantile τ (φ (a z.1)) z.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hφ.comp (ha.comp measurable_fst)))
      measurable_const measurable_const).sub measurable_const
  exact hq.stronglyMeasurable.smul (hw.meas.comp_measurable measurable_fst)

theorem Instruments.feature (hw : Instruments ν w) (K : Kernel S ℝ) [IsMarkovKernel K]
    (hG : 0 ≤ G) (hg : ∀ s, ‖w s‖ ≤ G) (ha : Measurable a)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) (hφ : Measurable φ) :
    Feature (ν ⊗ₘ K) (centered ν K w a τ φ) (G+1) 1 := by
  refine ⟨(hw.raw_meas ha τ hφ).sub stronglyMeasurable_const,?_,
    hw.centered_norm K ha hτ hg hφ,?_,⟨by positivity,zero_le_one⟩⟩
  · unfold centered
    rw [integral_sub (hw.integrable_score K ha hφ hτ) (integrable_const _)]
    simp [moment]
  · intro v
    simpa only [one_pow, one_mul] using hw.centered_second K ha hφ hτ v

omit [CompleteSpace E] in
theorem Instruments.raw_difference (hw : Instruments ν w) (ha : Measurable a)
    (h : BoundedDensity K F) (hF : 0 ≤ F) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hle : ψ ≤ φ) (hε : 0 ≤ ε) (hb : ∀ z, φ z - ψ z ≤ ε)
    (τ : ℝ) (v : E) :
    let y := fun z => ⟪v,raw w a τ φ z - raw w a τ ψ z⟫^2
    Integrable y (ν ⊗ₘ K) ∧ ∫ z, y z ∂(ν ⊗ₘ K) ≤ F * ε * ‖v‖^2 := by
  intro y
  let I := fun s => Set.Ioc (ψ (a s)) (φ (a s))
  have he (z : S × ℝ) : y z = ⟪v,w z.1⟫^2 * (I z.1).indicator (1 : ℝ → ℝ) z.2 := by
    unfold y raw
    rw [← sub_smul, real_inner_smul_right,quantile_gap τ _ (hle _),mul_pow]
    by_cases hz : z.2 ∈ I z.1
    · simp [show z.2 ∈ Set.Ioc (ψ (a z.1)) (φ (a z.1)) from hz,hz]
    · simp [show z.2 ∉ Set.Ioc (ψ (a z.1)) (φ (a z.1)) from hz,hz]
  have hi : Integrable (fun s => ⟪v,w s⟫^2) ((ν ⊗ₘ K).map Prod.fst) := by
    change Integrable _ (ν ⊗ₘ K).fst
    rw [Measure.fst_compProd]
    exact hw.square v
  have hm : StronglyMeasurable (fun z => ⟪v,raw w a τ φ z - raw w a τ ψ z⟫) :=
    stronglyMeasurable_const.inner ((hw.raw_meas ha τ hφ).sub (hw.raw_meas ha τ hψ))
  have hy : Integrable y (ν ⊗ₘ K) := by
    refine (hi.comp_measurable measurable_fst).mono' (hm.pow 2).aestronglyMeasurable
      (.of_forall fun z => ?_)
    change ‖y z‖ ≤ ⟪v,w z.1⟫^2
    rw [he]
    by_cases hz : z.2 ∈ I z.1 <;> simp [hz,Real.norm_of_nonneg (sq_nonneg _),sq_nonneg]
  refine ⟨hy,?_⟩
  rw [Measure.integral_compProd hy]
  refine (integral_mono_of_nonneg
    (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((hw.square v).const_mul (F*ε)) (.of_forall fun s => ?_)).trans ?_
  · dsimp only
    simp_rw [he]
    rw [integral_const_mul, integral_indicator_one measurableSet_Ioc, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.interval hF s hε (hb _)) (sq_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hw.bessel v) (by positivity)

theorem Instruments.increment_feature (hw : Instruments ν w) (ha : Measurable a)
    (h : BoundedDensity K F) (hF : 0 ≤ F) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hle : ψ ≤ φ) (hε : 0 ≤ ε) (hb : ∀ z, φ z - ψ z ≤ ε)
    (hG : 0 ≤ G) (hg : ∀ s, ‖w s‖ ≤ G) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Feature (ν ⊗ₘ K) (centered ν K w a τ φ - centered ν K w a τ ψ)
      (2*(G+1)) (Real.sqrt (F*ε)) := by
  have h₁ := hw.feature K hG hg ha hτ hφ
  have h₂ := hw.feature K hG hg ha hτ hψ
  refine ⟨h₁.meas.sub h₂.meas, ?_, ?_, ?_, ⟨by positivity,by positivity⟩⟩
  · rw [integral_sub' h₁.int h₂.int,h₁.centered,h₂.centered,sub_zero]
  · intro z
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁.bound z) (h₂.bound z))
  · intro v
    let y := fun z => raw w a τ φ z - raw w a τ ψ z
    have hi : Integrable y (ν ⊗ₘ K) :=
      (hw.integrable_score K ha hφ hτ).sub (hw.integrable_score K ha hψ hτ)
    have he (z : S × ℝ) :
        (centered ν K w a τ φ - centered ν K w a τ ψ) z = y z - ∫ t, y t ∂(ν ⊗ₘ K) := by
      unfold y raw centered moment
      rw [integral_sub (hw.integrable_score K ha hφ hτ) (hw.integrable_score K ha hψ hτ),
          Pi.sub_apply,sub_sub_sub_comm]
    obtain ⟨hint,hs⟩ := hw.raw_difference ha h hF hφ hψ hle hε hb τ v
    simp_rw [he,Real.sq_sqrt (mul_nonneg hF hε)]
    exact (centered_square_le hi v hint).trans hs

def incrementFactor (F : ℝ) := 2*F + F^2

theorem Instruments.increment_kernel {j : ℕ} (e : OrthonormalBasis (Fin j) ℝ E)
    (hJ : Real.sqrt j ≤ G) (hsmall : ε ≤ 1) (hw : Instruments ν w) (ha : Measurable a)
    (h : BoundedDensity K F) (hF : 0 ≤ F) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hle : ψ ≤ φ) (hε : 0 ≤ ε) (hb : ∀ z, φ z - ψ z ≤ ε)
    (hG : 0 ≤ G) (hg : ∀ s, ‖w s‖ ≤ G) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    KernelBounds (ν ⊗ₘ K) (kernelDifference (centered ν K w a τ φ) (centered ν K w a τ ψ))
      (2*(G+1)^2) (2*(G+1)) (2*(G+1)*Real.sqrt (incrementFactor F*ε)) (2*Real.sqrt (incrementFactor F*ε)) := by
  have hp := hw.feature K hG hg ha hτ hψ
  have hi := hw.increment_feature ha h hF hφ hψ hle hε hb hG hg hτ
  have hf : F ≤ incrementFactor F := by unfold incrementFactor; nlinarith [sq_nonneg F]
  refine kernel_bounds (hw.feature K hG hg ha hτ hφ) hp hi
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hf hε)) ((hp.kernel_second e hi).trans ?_)
  have hj : (j:ℝ) ≤ (G+1)^2 := by
    simpa only [Real.sq_sqrt (Nat.cast_nonneg j)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt j ≤ G+1 by linarith) 2
  have hε₂ := mul_le_of_le_one_right hε hsmall
  have he : (F*ε)^2 ≤ F^2*ε := by
    rw [mul_pow,sq ε]
    exact mul_le_mul_of_nonneg_left hε₂ (sq_nonneg _)
  have hiF := hF.trans hf
  rw [show (4:ℕ) = 2*2 by decide, pow_mul,Real.sq_sqrt (mul_nonneg hF hε),
    mul_pow (2*(G+1)) _ 2,Real.sq_sqrt (mul_nonneg hiF hε)]
  have hb' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j)
  have hj' := mul_le_mul_of_nonneg_right hj (mul_nonneg hiF hε)
  have hn := mul_nonneg (Nat.cast_nonneg j) (mul_nonneg hiF hε)
  unfold incrementFactor at *
  linarith only [hb', hj', hn]

theorem Instruments.fixed_kernel (hw : Instruments ν w) (K : Kernel S ℝ) [IsMarkovKernel K]
    (ha : Measurable a) (hφ : Measurable φ) (hG : 0 ≤ G)
    (hg : ∀ s, ‖w s‖ ≤ G) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    KernelBounds (ν ⊗ₘ K) (kernelDifference (centered ν K w a τ φ) 0)
      (2*(G+1)^2) (2*(G+1)) (2*(G+1)*1) (2*1) := by
  have h₁ := hw.feature K hG hg ha hτ hφ
  have h₂ : Feature (ν ⊗ₘ K) (0 : S × ℝ → E) (G+1) 1 := by
    exact ⟨stronglyMeasurable_const,by simp,fun z => by simp; positivity,
      fun v => by simp,⟨by positivity,zero_le_one⟩⟩
  refine kernel_bounds h₁ h₂ (S := G+1) (σ := 1) (by rw [sub_zero]; exact h₁) le_rfl ?_
  simp only [kernelDifference,Pi.zero_apply,inner_zero_right,sub_zero]
  nlinarith [h₁.cross_second h₁]

end
end AHT.Power
