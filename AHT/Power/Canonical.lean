import AHT.Power.QuadraticVariance
import AHT.Power.EndpointChain

/-!
# From the quantile sample to the coarsest endpoint bound

The selected instrument vector has directional second moments at most the
squared norm of the tested direction. Centering can only reduce these
second moments. The statistic is normalized by the sample size and a
positive scale, which in the application is τ(1−τ)√J.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {n : ℕ} {Ω E X S : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure S} [IsProbabilityMeasure ν]
  {K : Kernel S ℝ} [IsMarkovKernel K] {G τ : ℝ}
  {w : S → E} {a : S → X} {φ : X → ℝ}

theorem centered_square_le {f : Ω → E} (hi : Integrable f P) (v : E)
    (hv : Integrable (fun ω => ⟪v,f ω⟫ ^ 2) P) :
    ∫ ω, ⟪v,f ω - ∫ u, f u ∂P⟫ ^ 2 ∂P ≤ ∫ ω, ⟪v,f ω⟫ ^ 2 ∂P := by
  let m := ⟪v,∫ u, f u ∂P⟫
  have he (ω : Ω) : ⟪v,f ω - ∫ u, f u ∂P⟫ ^ 2 =
      ⟪v,f ω⟫^2 - (2*m)*⟪v,f ω⟫ + m^2 := by
    rw [inner_sub_right]
    unfold m
    ring
  have ht := (hi.const_inner (𝕜 := ℝ) v).const_mul (2*m)
  have hdiff : Integrable (fun ω => ⟪v,f ω⟫^2 - (2*m)*⟪v,f ω⟫) P := hv.sub ht
  simp_rw [he]
  rw [integral_add hdiff (integrable_const _), integral_sub hv ht,
    integral_const_mul, integral_inner hi]
  simp only [integral_const,probReal_univ,one_smul]
  unfold m
  nlinarith [sq_nonneg ⟪v,∫ u, f u ∂P⟫]

theorem Instruments.centered_second (hw : Instruments ν w) (K : Kernel S ℝ) [IsMarkovKernel K]
    (ha : Measurable a) (hφ : Measurable φ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (v : E) :
    ∫ z, ⟪v,centered ν K w a τ φ z⟫^2 ∂(ν ⊗ₘ K) ≤ ‖v‖^2 := by
  let f (z : S × ℝ) := quantile τ (φ (a z.1)) z.2 • w z.1
  have hi : Integrable f (ν ⊗ₘ K) := hw.integrable_score K ha hφ hτ
  have hv : Integrable (fun s => ⟪v,w s⟫^2) ((ν ⊗ₘ K).map Prod.fst) := by
    change Integrable _ (ν ⊗ₘ K).fst
    rw [Measure.fst_compProd]
    exact hw.square v
  have hl (z : S × ℝ) : ⟪v,f z⟫ ^ 2 ≤ ⟪v,w z.1⟫ ^ 2 := by
    unfold f
    rw [real_inner_smul_right,mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (quantile_bound hτ _ _)
  have hsq : Integrable (fun z => ⟪v,f z⟫ ^ 2) (ν ⊗ₘ K) := by
    refine (hv.comp_measurable measurable_fst).mono'
      ((hi.const_inner (𝕜 := ℝ) v).aestronglyMeasurable.pow 2) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hl z
  refine (centered_square_le hi v hsq).trans ((integral_mono hsq
    (hv.comp_measurable measurable_fst) hl).trans ?_)
  simp only [Function.comp_apply]
  rw [← integral_map measurable_fst.aemeasurable hv.aestronglyMeasurable]
  change ∫ s, ⟪v,w s⟫^2 ∂(ν ⊗ₘ K).fst ≤ _
  rw [Measure.fst_compProd]
  exact hw.bessel v

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [IsProbabilityMeasure P] in
theorem Instruments.centered_sample (hw : Instruments ν w) (hg : ∀ s, ‖w s‖ ≤ G)
    (ha : Measurable a) (hφ : Measurable φ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {Z : Fin n → Ω → S × ℝ} (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) :
    CenteredSample P (fun i => centered ν K w a τ φ ∘ Z i) (G+1) := by
  have hq : Measurable fun z : S × ℝ => quantile τ (φ (a z.1)) z.2 := by
    unfold quantile
    exact (Measurable.ite (measurableSet_le measurable_snd (hφ.comp (ha.comp measurable_fst)))
      measurable_const measurable_const).sub measurable_const
  have hc : Measurable (centered ν K w a τ φ) :=
    (hq.smul (hw.meas.measurable.comp measurable_fst)).sub measurable_const
  refine ⟨fun i => hc.comp (hm i),hi.comp _ (fun _ => hc),?_,?_,?_⟩
  · intro i
    simp only [Function.comp_apply]
    rw [← integral_map (hm i).aemeasurable hc.aestronglyMeasurable,hz i]
    unfold centered
    rw [integral_sub (hw.integrable_score K ha hφ hτ) (integrable_const _)]
    simp [moment]
  · intro i ω
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hw.moment_norm K ha hφ hτ))
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (quantile_bound hτ _ _)).trans (hg _)
  · intro i v
    have hv : StronglyMeasurable (fun z => ⟪v,centered ν K w a τ φ z⟫) :=
      stronglyMeasurable_const.inner hc.stronglyMeasurable
    simp only [Function.comp_apply]
    have hp : StronglyMeasurable (fun z => ⟪v,centered ν K w a τ φ z⟫^2) := hv.pow 2
    rw [← integral_map (hm i).aemeasurable hp.aestronglyMeasurable,hz i]
    exact hw.centered_second K ha hφ hτ v

def canonical (ν : Measure S) (K : Kernel S ℝ) (w : S → E) (a : S → X)
    (τ : ℝ) (Z : Fin n → Ω → S × ℝ) (d : ℝ) (ω : Ω) (φ : X → ℝ) :=
  quadratic (fun i => centered ν K w a τ φ (Z i ω)) / ((n:ℝ)*d)

variable {Z : Fin n → Ω → S × ℝ} {d x D : ℝ} {H : Set (X → ℝ)}

theorem Instruments.canonical_second (hw : Instruments ν w) (hg : ∀ s, ‖w s‖ ≤ G)
    (ha : Measurable a) (hφ : Measurable φ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) (hn : 0 < n) (d : ℝ) :
    Integrable (fun ω => (canonical ν K w a τ Z d ω φ)^2) P ∧
      (∫ ω, (canonical ν K w a τ Z d ω φ)^2 ∂P) ≤ 2*(G+1)^2 / d^2 := by
  have hc := hw.centered_sample hg ha hφ hτ hm hi hz
  simp only [canonical,div_pow]
  refine ⟨hc.quadratic_int.div_const _, ?_⟩
  rw [integral_div,mul_pow]
  refine (div_le_div_of_nonneg_right hc.quadratic_variance (by positivity)).trans ?_
  rw [mul_div_mul_left _ _ (by positivity : (n:ℝ)^2 ≠ 0)]

/-- No concentration hypothesis is needed at depth zero. -/
theorem Tree.coarsest_probability (T : Tree H) (hw : Instruments ν w)
    (hg : ∀ s, ‖w s‖ ≤ G) (ha : Measurable a) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) (hn : 0 < n) (d : ℝ) (hx : 0 < x)
    (hD : Real.log (Fintype.card (T.Node 0)) ≤ D) :
    P.real (T.initialBad (canonical ν K w a τ Z d) x) ≤
      Real.exp D * (2*(G+1)^2 / d^2 / x^2) := by
  have hv (φ : H) := hw.canonical_second hg ha (T.band 0 φ).lo_meas hτ hm hi hz hn d
  exact T.initial_bound P _ (by positivity) hx hD (fun f => (hv f).1) (fun f => (hv f).2)

end
end AHT.Power
