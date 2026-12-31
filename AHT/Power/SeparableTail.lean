import AHT.Power.Directional
import AHT.UpperBound.Concentration

/-!
# Unit-vector tails for a pointwise measurable class

Select one countable subclass of scores before fixing the direction.
The empirical sum and its population centering both pass to the limit.
This allows the countable Bousquet input to control the original class.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology AHT.Empirical
open scoped RealInnerProductSpace

variable {X Ω : Type*} [MeasurableSpace Ω] {H : Set (X → ℝ)}
  {ρ : (X → ℝ) → Ω → ℝ} {S : ℕ → H} {G : ℝ} {n : ℕ}

def DenseScores (ρ : (X → ℝ) → Ω → ℝ) (S : ℕ → H) : Prop :=
  ∀ f : H, ∃ k : ℕ → ℕ, ∀ z, Tendsto (fun i => ρ (S (k i)).val z) atTop (𝓝 (ρ f.val z))

theorem dense_scores (hH : H.Nonempty) (hm : PointwiseMeasurable (ρ '' H)) :
    ∃ S : ℕ → H, DenseScores ρ S := by
  obtain ⟨_,D,hsub,hc,hd⟩ := hm
  obtain ⟨f,hf⟩ := hH
  obtain ⟨u,hu,_⟩ := hd _ (Set.mem_image_of_mem _ hf)
  obtain ⟨v,hv⟩ := hc.exists_eq_range ⟨u 0,hu 0⟩
  have hs (i : ℕ) : ∃ f : H, ρ f.val = v i := by
    obtain ⟨g,hg,he⟩ := hsub (show v i ∈ D by rw [hv]; exact Set.mem_range_self i)
    exact ⟨⟨g,hg⟩,he⟩
  choose S hS using hs
  refine ⟨S,fun g => ?_⟩
  obtain ⟨a,ha,ht⟩ := hd _ (Set.mem_image_of_mem _ g.property)
  rw [hv] at ha
  choose k hk using fun i => Set.mem_range.mp (ha i)
  refine ⟨k,fun z => ?_⟩
  simp only [hS,hk]
  exact ht z

theorem dense_sup (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : H → Ω → ℝ} (hm : ∀ f, Measurable (Y f)) (hb : ∀ f z, |Y f z| ≤ G)
    (hd : ∀ f : H, ∃ k : ℕ → ℕ, ∀ z, Tendsto (fun i => Y (S (k i)) z) atTop (𝓝 (Y f z)))
    (f : H) (z : Fin n → Ω) :
    |∑ j, center P Y f (z j)| ≤ supSum (center P (Y ∘ S)) n z := by
  obtain ⟨k,hk⟩ := hd f
  have ht := tendsto_integral_of_dominated_convergence (μ := P) (F := fun i => Y (S (k i)))
    (f := Y f) (fun _ => G) (fun i => (hm _).aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _ _) (.of_forall hk)
  have hs : Tendsto (fun i => ∑ j, center P Y (S (k i)) (z j)) atTop
      (𝓝 (∑ j, center P Y f (z j))) := tendsto_finsetSum _ fun j _ => (hk (z j)).sub ht
  have hbound : BddAbove (Set.range fun i => |∑ j, center P (Y ∘ S) i (z j)|) := by
    refine ⟨n * (2*G),?_⟩
    rintro _ ⟨i,rfl⟩
    exact bound_sum (norm_center (μ := P) (f := Y ∘ S) (fun i => hb (S i))) n z i
  exact le_of_tendsto hs.abs (.of_forall fun i => le_ciSup hbound (k i))

variable {E W : Type*} [MeasurableSpace X] [MeasurableSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure W} [IsProbabilityMeasure ν]
  {K : Kernel W ℝ} [IsMarkovKernel K] {w : W → E} {a : W → X} {τ : ℝ}

def score (a : W → X) (τ : ℝ) (φ : X → ℝ) (z : W × ℝ) :=
  quantile τ (φ (a z.1)) z.2

def weighted (w : W → E) (a : W → X) (τ : ℝ) (v : E) (f : H) (z : W × ℝ) :=
  ⟪v,w z.1⟫ * score a τ f.val z

omit [CompleteSpace E] [MeasurableSpace X] [MeasurableSpace W] in
theorem weighted_bound (hg : ∀ s, ‖w s‖ ≤ G) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    {v : E} (hv : ‖v‖ = 1) (f : H) (z : W × ℝ) :
    |weighted w a τ v f z| ≤ G := by
  rw [weighted,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (quantile_bound hτ _ _)).trans ?_
  exact (abs_real_inner_le_norm _ _).trans (by rw [hv,one_mul]; exact hg _)

omit [CompleteSpace E] [IsProbabilityMeasure ν] in
theorem weighted_meas (hw : Instruments ν w) (ha : Measurable a) (hH : ∀ f ∈ H, Measurable f)
    (τ : ℝ) (v : E) (f : H) : Measurable (weighted w a τ v f) := by
  have h₁ : StronglyMeasurable fun z : W × ℝ => ⟪v,w z.1⟫ :=
    stronglyMeasurable_const.inner (hw.meas.comp_measurable measurable_fst)
  have h₂ : Measurable (score a τ f.val) :=
    (Measurable.ite (measurableSet_le measurable_snd
      ((hH _ f.property).comp (ha.comp measurable_fst))) measurable_const measurable_const).sub
        measurable_const
  exact h₁.measurable.mul h₂

omit [CompleteSpace E] [MeasurableSpace X] in
theorem weighted_second (hw : Instruments ν w) (K : Kernel W ℝ) [IsMarkovKernel K]
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) {v : E} (hv : ‖v‖ = 1) (f : H) :
    ∫ z, (weighted w a τ v f z)^2 ∂(ν ⊗ₘ K) ≤ 1 := by
  have hi : Integrable (fun s => ⟪v,w s⟫^2) ((ν ⊗ₘ K).map Prod.fst) := by
    change Integrable _ (ν ⊗ₘ K).fst
    rw [Measure.fst_compProd]
    exact hw.square v
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.comp_measurable measurable_fst) (.of_forall fun z => ?_)).trans ?_
  · dsimp only [weighted, Function.comp_apply]
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (quantile_bound hτ _ _)
  · simp only [Function.comp_apply]
    rw [← integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable]
    change ∫ s, ⟪v,w s⟫^2 ∂(ν ⊗ₘ K).fst ≤ _
    rw [Measure.fst_compProd]
    simpa [hv] using hw.bessel v

theorem weighted_center (hw : Instruments ν w) (K : Kernel W ℝ) [IsMarkovKernel K]
    (ha : Measurable a) (hH : ∀ f ∈ H, Measurable f) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (v : E) (f : H) (z : W × ℝ) :
    center (ν ⊗ₘ K) (weighted w a τ v) f z = ⟪v,centered ν K w a τ f.val z⟫ := by
  have hi := hw.integrable_score K ha (hH _ f.property) hτ
  unfold center weighted score centered moment
  rw [inner_sub_right, ← integral_inner hi]
  simp only [real_inner_smul_right,mul_comm]

/-- `M` bounds the expected supremum divided by the square root of the sample size.
The only concentration input is the explicit Bousquet proposition. -/
theorem unit_tail (external : Bousquet (W × ℝ) ℕ)
    (hw : Instruments ν w) (hG : 0 < G) (hg : ∀ s, ‖w s‖ ≤ G)
    (ha : Measurable a) (hH : ∀ f ∈ H, Measurable f) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hd : DenseScores (score a τ) S) (hn : 0 < n) {M : ℝ}
    (hM : ∀ v : E, ‖v‖ = 1 → expectedProcess (ν ⊗ₘ K) (weighted w a τ v ∘ S) n ≤ M) :
    UnitTail (iid (ν ⊗ₘ K) n) (empirical (H := H) ν K w a τ (fun i z => z i))
      (tailBound (2*(M*Real.sqrt n)/n) (Real.sqrt (2*n)/n) (4*G/n)) := by
  intro t ht v hv
  let Y : H → W × ℝ → ℝ := weighted w a τ v
  let μ := ν ⊗ₘ K
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : ∀ f, Measurable (Y f) := weighted_meas hw ha hH τ v
  have hb : ∀ f z, |Y f z| ≤ G := weighted_bound hg hτ hv
  have hsq : ∀ i, ∫ z, (Y (S i) z)^2 ∂μ ≤ 1 := fun i => weighted_second hw K hτ hv (S i)
  have hc := concentration (μ := μ) (f := Y ∘ S) external (fun i => hm (S i)) hG
    (fun i => hb (S i)) hsq hn (zero_le_one.trans ht)
  have hmean : (∫ z, supSum (center μ (Y ∘ S)) n z ∂iid μ n) ≤ M * Real.sqrt n :=
    (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mp (hM v hv)
  have hd' (f : H) : ∃ k : ℕ → ℕ, ∀ z, Tendsto (fun i => Y (S (k i)) z) atTop (𝓝 (Y f z)) := by
    obtain ⟨k,hk⟩ := hd f
    exact ⟨k, fun z => (hk z).const_mul ⟪v,w z.1⟫⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hc
  rintro z ⟨f,hf⟩
  have hu := dense_sup μ hm hb hd' f z
  have he (j : Fin n) : center μ Y f (z j) = ⟪v,centered ν K w a τ f.val (z j)⟫ :=
    weighted_center hw K ha hH hτ v f _
  simp only [he, ← inner_sum] at hu
  unfold empirical at hf
  rw [real_inner_smul_right,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹),
    inv_mul_eq_div,lt_div_iff₀ hpos] at hf
  refine le_trans ?_ (hf.le.trans hu)
  unfold tailBound
  rw [show 2*t*(n:ℝ) = 2*(n:ℝ)*t by ring,Real.sqrt_mul (by positivity)]
  have hid : (2*(M*Real.sqrt n)/n + Real.sqrt (2*n)/n * Real.sqrt t + 4*G/n * t) * n =
      2*(M*Real.sqrt n) + Real.sqrt (2*n)*Real.sqrt t + 4*G*t := by field_simp
  rw [hid]
  linarith

end
end AHT.Power
