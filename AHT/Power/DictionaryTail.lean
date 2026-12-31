import AHT.Power.DirectionBounds

/-! B.16 uses B.7 on the original K coordinates, with the isometry
representing the transpose of the J by K matrix. -/
namespace AHT.Power
noncomputable section
open MeasureTheory ProbabilityTheory Blocks Empirical Real Module
open scoped RealInnerProductSpace

universe u
variable {I X W : Type*} {Z : Type u}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ] {B C K q t : ℝ}
  {S : Set I} {n J k : ℕ} {A : Tree (D.eval '' S)} {Q : W → Vec J}

/-- Dictionary and row frame before projection. -/
def Source (D : Design I X W Z) (μ : Measure Z) (Q : W → Vec J) (C : ℝ) (k : ℕ) : Prop :=
  ∃ (U : Vec J →ₗᵢ[ℝ] Vec k) (b : W → Vec k), Q = rowInstrument U b ∧
    StronglyMeasurable b ∧ (∀ w, ‖b w‖ ≤ C*√k) ∧
    (∀ v, (∫ z, ⟪v,b (D.w z)⟫^2 ∂μ) = ‖v‖^2)

omit [IsProbabilityMeasure μ] in
theorem Source.of_frame (U : Vec J →ₗᵢ[ℝ] Vec k) {b : W → Vec k} {Λ : ℝ}
    (hm : StronglyMeasurable b) (hg : ∀ w, ‖b w‖ ≤ C*√k)
    (hv : ∀ v, (∫ z, ⟪v,b (D.w z)⟫^2 ∂μ) = ‖v‖^2)
    (hd : 1 ≤ Λ) :
    Source D μ (rowInstrument U b) (max 1 (C*√Λ)) k := by
  refine ⟨U,b,rfl,hm,fun w => (hg w).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)),hv⟩
  rcases le_total C 1 with h|h
  · exact h.trans (le_max_left _ _)
  exact (le_mul_of_one_le_right (zero_le_one.trans h)
    (show 1 ≤ √Λ by simpa using sqrt_le_sqrt hd)).trans (le_max_right _ _)

namespace Data
variable (h : Data μ A Q C K q) (F : D.ConditionalDensity μ B)
  {b : W → Vec k} (g : Data μ A b C K q)
  {U : Vec J →ₗᵢ[ℝ] Vec k} (e : Q = rowInstrument U b)

include h g e

theorem pullback (v : Vec J) {f : X → ℝ} (hf : f ∈ A.extended) (z : Z) :
    ⟪v,residual F Q f (D.observation z)⟫ = ⟪U v,residual F b f (D.observation z)⟫ := by
  rw [← direction_eq F (selected_instruments D h.hm h.hg h.hv) v (extended_meas A _ hf),
    ← direction_eq F (selected_instruments D g.hm g.hg g.hv) (U v) (extended_meas A _ hf)]
  have ew : instrumentWeight D Q v = instrumentWeight D b (U v) := by
    funext z
    simp only [e,instrumentWeight,rowInstrument,Spectral.analysisMap,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [ew]

theorem fixed_K (hn : 0 < n) (ht : 0 ≤ t) (v : Vec J) (hv : ‖v‖ = 1) :
    (iid μ n).real {x | ∃ f ∈ A.extended, fullBudget K q C n k t <
      |⟪v,∑ i, sampleResidual F Q x f i⟫|} ≤ exp (-t) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (g.full F hn ht (U v) ((U.norm_map v).trans hv))
  rintro x ⟨f,hf,hx⟩
  refine ⟨f,hf,?_⟩
  rw [inner_sum] at hx ⊢
  change _ < |∑ i, ⟪v,residual F Q f (D.observation (x i))⟫| at hx
  simp_rw [h.pullback F g e v hf] at hx
  exact hx

theorem gap_K (hB : 0 ≤ B) (hn : 0 < n) (ht : 0 ≤ t) (L : ℕ)
    (v : Vec J) (hv : ‖v‖ = 1) :
    (iid μ n).real {x | ∃ f : D.eval '' S, gapBudget K q C n k ((2*(B+1))*eta L) t <
      |⟪v,∑ i, (sampleResidual F Q x f.val i - sampleResidual F Q x (A.lower L f) i)⟫|} ≤
        exp (-t) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (g.gap F hB hn ht L (U v) ((U.norm_map v).trans hv))
  rintro x ⟨f,hx⟩
  refine ⟨f,?_⟩
  simp only [inner_sum,inner_sub_right] at hx ⊢
  change _ < |∑ i, (⟪v,residual F Q f.val (D.observation (x i))⟫ -
    ⟪v,residual F Q (A.lower L f) (D.observation (x i))⟫)| at hx
  simp_rw [h.pullback F g e v (Or.inl f.property),h.pullback F g e v (A.lower_mem L f)] at hx
  exact hx

/-- The norm comparison preceding the last inequality of the rough vector bound. -/
theorem contraction (hn : 0 < n) (x : Fin n → Z) {f : X → ℝ} (hf : f ∈ A.extended) :
    ‖∑ i, sampleResidual F Q x f i‖ ≤
      ‖vectorDev (expanded D) μ (b ∘ D.w) x f‖ * n := by
  let y := ∑ i, sampleResidual F Q x f i
  let z := vectorDev (expanded D) μ (b ∘ D.w) x f
  have hi : ⟪U y,z⟫ = ‖y‖^2 / n := by
    unfold z
    rw [inner_vectorDev _ _ (g.hm.comp_measurable D.w_meas) (fun z => g.hg (D.w z)),
      deviation,← real_inner_self_eq_norm_sq]
    congr 1
    conv_rhs => rhs; unfold y
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    change direction (expanded D) μ (instrumentWeight D b (U y)) f (x i) = _
    rw [direction_eq F (selected_instruments D g.hm g.hg g.hv) (U y) (extended_meas A _ hf),
      ← h.pullback F g e y hf]
    rfl
  have hu := real_inner_le_norm (U y) z
  rw [hi,U.norm_map,div_le_iff₀ (by positivity)] at hu
  change ‖y‖ ≤ ‖z‖ * n
  rcases (norm_nonneg y).eq_or_lt with he|hp
  · rw [← he]; positivity
  exact le_of_mul_le_mul_left (by linarith) hp

theorem vector_K (hn : 0 < n) (hq : 1 ≤ q) (ht : 1 ≤ t) :
    (iid μ n).real {x | ∃ f : A.extended, 30 * fullBudget K q C n k (k+t) <
      ‖∑ i, sampleResidual F Q x f.val i‖} ≤ exp (-t) := by
  have hl : 1 ≤ (finrank ℝ (Vec k):ℝ) := by
    rw [finrank_euclideanSpace,Fintype.card_fin]; exact g.hJ
  have hh := vector_of_scalar (expanded D) μ (g.hm.comp_measurable D.w_meas)
    (fun z => g.hg (D.w z)) A.extended hn hl (thresholdConstant_pos g.hk g.hC q).le ht
    (q := q) (fun s hs v hv => by
      rw [finrank_euclideanSpace,Fintype.card_fin]
      obtain ⟨hm,hb,hi,hc⟩ := g.weight hv
      exact scalar_tail (expanded D) μ g.hne (expanded_pointwise A g.hpm)
        g.bo hm hb hi g.hC g.hJ g.hk hn (zero_le_one.trans hs) hc)
  have hr : vectorRate q n k = scalarRate q n k := by
    rcases hq.eq_or_lt with he|hu
    · simp [vectorRate,scalarRate,correction,← he]
    · simp [vectorRate,scalarRate,hu,hu.ne']
  rw [finrank_euclideanSpace,Fintype.card_fin,hr] at hh
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hh
  rintro x ⟨f,hx⟩
  refine ⟨f.val,f.property,?_⟩
  have hu := hx.trans_le (h.contraction F g e hn x f.property)
  unfold fullBudget at hu
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hu]

end Data
end
end AHT.Power
