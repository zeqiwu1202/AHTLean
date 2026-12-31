import AHT.Power.ConditionalLeave

/-!
# Finite sample bounds for the actual canonical statistic

The thresholds are deterministic formulas. Both statements apply to the
original product sample, and their probability bounds are uniform in the
choice of the law and of the restricted class.
-/

namespace AHT.Power
noncomputable section
open MeasureTheory Blocks Empirical Real Module
open scoped RealInnerProductSpace

def roughThreshold (K C q B c d : ℝ) (n J k L : ℕ) (t s u : ℝ) :=
  kernelCost c (C*√J+1) 1 J d * fourTerms n J 1 t +
    roughError n (C*√J) (countThreshold B n L)
      (2*(30 * fullBudget K q C n k (k+u)))
      (√(width J)*(2*gapBudget K q C n k ((2*(B+1))*eta L) s)) (B*eta L) / (n*d)

def roughProb (B D₀ q : ℝ) (n J L : ℕ) (t s u : ℝ) :=
  exp (D₀ * eta L ^ (-q) - (t-2)) + (exp (D₀ * eta L ^ (-q) - countRate B * (n * eta L)) +
    (width J * exp (width J * log 5 - s) + exp (-u)))

def smoothThreshold (D₀ K C q B c d : ℝ) (n J k L : ℕ) (x s u : ℝ) :=
  x + 2*kernelCost c (C*√J+1) (incrementFactor B) J d * edgeSum (edgeCoeff D₀ q x) q n L +
    smoothError n (C*√J) (countThreshold B n L)
      (C*√J*fullBudget K q C n k s)
      (√J*fullBudget K q C n k u) (B*eta L) / (n*d)

def smoothProb (B D₀ C q d : ℝ) (n J L : ℕ) (x s u : ℝ) :=
  exp D₀ * (2*(C*√J+1)^2 / d^2 / x^2) + 2 * exp (-x) +
    (exp (D₀ * eta L ^ (-q) - countRate B * (n * eta L)) + (n*exp (-s) + J*exp (-u)))

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
  {B C K q t d D₀ c s u x : ℝ} {S : Set I} {n J L : ℕ}
  {A : Tree (D.eval '' S)} {Q : W → Vec J}

theorem coordinate_union {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (R : Ω → T → Vec J) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : Vec J, ‖v‖ = 1 → P.real {ω | ∃ f, b < |⟪v,R ω f⟫|} ≤ exp (-u)) :
    P.real {ω | ∃ f, √J*b < ‖R ω f‖} ≤ J*exp (-u) := by
  let e := EuclideanSpace.basisFun (Fin J) ℝ
  let E (i : Fin J) := {ω | ∃ f, b < |⟪e i,R ω f⟫|}
  refine (measureReal_mono (s₂ := ⋃ i, E i) ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum
      (fun i _ => h (e i) (e.orthonormal.1 i))).trans (by simp)))
  rintro ω ⟨f,hf⟩
  by_contra hn
  have hh (i : Fin J) : ‖R ω f i‖ ≤ b := by
    have hi : |⟪e i,R ω f⟫| ≤ b :=
      le_of_not_gt fun ht => hn (Set.mem_iUnion.mpr ⟨i,f,ht⟩)
    simpa [e,EuclideanSpace.inner_single_left] using hi
  apply (not_le.mpr hf)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq_sqrt (by positivity),
    EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_card_nsmul _ _ (b^2) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hh i) 2)).trans (by simp)

namespace Data

variable (h : Data μ A Q C K q)
variable {k : ℕ} {b : W → Vec k} {U : Vec J →ₗᵢ[ℝ] Vec k}
  (g : Data μ A b C K q) (e : Q = rowInstrument U b)
include h g e

theorem rough (F : D.ConditionalDensity μ B) (hB : 0 ≤ B)
    (gn : GineNickl (Fin n → Z) ((X × W) × ℝ) c)
    (hn : 2 ≤ n) (hd : 0 < d) (ht : 0 < t) (hs : 0 ≤ s) (hu : 1 ≤ u) (hq : 1 ≤ q)
    (htree : log (Fintype.card (A.Node L)) ≤ D₀ * eta L ^ (-q)) :
    (iid μ n).real (absoluteBad (statistic F Q d) (D.eval '' S)
      (roughThreshold K C q B c d n J k L t s u)) ≤ roughProb B D₀ q n J L t s u := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  have hw := selected_instruments D h.hm h.hg h.hv
  have hn' : 0 < n := by omega
  have hj := zero_lt_one.trans_le h.hJ
  have hτ : D.τ ∈ Set.Icc (0:ℝ) 1 := ⟨D.level.1.le,D.level.2.le⟩
  refine A.rough_probability hw F.kernel_bounded hB h.hG (fun r => h.hg r.2)
    measurable_fst (image_meas D S) hτ (obs_meas D) (obs_indep D μ n) (obs_law F)
    hn' hd h.hj htree ?_ (g.gap_nonneg hn' _ s hs) (h.gap_K F g e hB hn' hs L)
    (mul_nonneg (by norm_num) (g.full_nonneg hn' (by linarith : 0 ≤ (k:ℝ)+u)))
    (h.vector_K F g e hn' hq hu)
  intro f
  exact gn.fixed hw h.hG (fun r => h.hg r.2) measurable_fst hτ
    (obs_meas D) (obs_indep D μ n) (obs_law F) hn hd hj ht (A.band L f).lo_meas

theorem smooth (F : D.ConditionalDensity μ B) (hB : 0 ≤ B)
    (gn : GineNickl (Fin n → Z) ((X × W) × ℝ) c)
    (hn : 2 ≤ n) (hd : 0 < d) (hD : 0 ≤ D₀) (hq : 0 < q) (hqs : q < 1) (hx : 0 < x)
    (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h₁ : edgeCoeff D₀ q x * eta L ^ (-q) ≤ J)
    (h₂ : J * (edgeCoeff D₀ q x * eta L ^ (-q)) ≤ n)
    (htree : ∀ i, log (Fintype.card (A.Node i)) ≤ D₀ * eta i ^ (-q)) :
    (iid μ n).real (negativeBad (statistic F Q d) (D.eval '' S)
      (smoothThreshold D₀ K C q B c d n J k L x s u)) ≤ smoothProb B D₀ C q d n J L x s u := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  have hw := selected_instruments D h.hm h.hg h.hv
  have hn' : 0 < n := by omega
  have hj := zero_lt_one.trans_le h.hJ
  have hτ : D.τ ∈ Set.Icc (0:ℝ) 1 := ⟨D.level.1.le,D.level.2.le⟩
  have hR := add_nonneg h.hG zero_le_one
  letI : MeasurableSpace (Vec J) := borel _
  letI : BorelSpace (Vec J) := ⟨rfl⟩
  refine A.smooth_probability hw F.kernel_bounded hB h.hG (fun r => h.hg r.2)
    measurable_fst (image_meas D S) hτ (obs_meas D) (obs_indep D μ n) (obs_law F)
    hn' hd hD hq hx hj (kernelCost_nonneg gn.1 hR hd (incrementFactor B) J) h₁ h₂ htree ?_
    (g.full_nonneg hn' hs) (h.leave F g e hn hqs hs) ?_
  · intro i _ f hf g hg hle hh t ht
    exact gn.increment (EuclideanSpace.basisFun (Fin J) ℝ)
      (le_mul_of_one_le_left (sqrt_nonneg _) h.hC) (eta_le_one _) hw F.kernel_bounded hB h.hG (fun r => h.hg r.2) measurable_fst hτ
      (obs_meas D) (obs_indep D μ n) (obs_law F) hn hd hj ht
      (extended_meas A _ hf) (extended_meas A _ hg) hle (eta_pos _).le hh
  · refine coordinate_union _ _ (g.full_nonneg hn' hu) ?_
    intro v hv
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h.fixed_K F g e hn' hu v hv)
    rintro z ⟨f,hf⟩
    exact ⟨f.val,f.property,hf⟩

end Data
end
end AHT.Power
