import AHT.UpperBound.ScalarTail
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Matching the scalar and vector expressions in Lemma B.7. -/
open MeasureTheory Real Module
noncomputable section
namespace AHT.Empirical

def vectorRate (q n L : ℝ) :=
  if q = 1 then (1 + log n) * √(log (2*L)/n) else n^(-1/(1+q))

theorem absorb_rate {n : ℕ} {L t : ℝ} (hn : 0 < n) (hl : 1 ≤ L) (ht : 0 ≤ t) (q : ℝ) :
    Net.fluctuation n L (L+t) + scalarRate q n L ≤
      3 * (Net.fluctuation n L (L+t) + vectorRate q n L) := by
  have hl' : 0 < L := by linarith
  have hp : 0 ≤ Net.fluctuation n L (L+t) := by unfold Net.fluctuation; positivity
  have hr := scalarRate_nonneg q hn L
  by_cases h : 1 < q
  · have he : vectorRate q n L = scalarRate q n L := by
      simp [vectorRate, scalarRate, h, ne_of_gt h]
    rw [he]
    linarith
  by_cases he : q = 1
  · have hh : vectorRate q n L = scalarRate q n L := by
      simp [vectorRate, scalarRate, correction, he]
    rw [hh]
    linarith
  simp only [vectorRate, scalarRate, h, he, correction, if_false, one_mul]
  have h₀ : 0 ≤ (n:ℝ)^(-1/(1+q)) := by positivity
  have hx : √(log (2*L)/n) ≤ 2 * Net.fluctuation n L (L+t) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hu : √((L+t)/n) ≤ Net.fluctuation n L (L+t) :=
      le_add_of_nonneg_right (by positivity)
    apply le_trans _ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 by norm_num)) 2)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [log_le_self (by positivity : 0 ≤ 2*L)])
      (by positivity)
  linarith

variable {H X W Z E : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Design H X W Z) (μ : Measure Z) [IsProbabilityMeasure μ]

def vectorDev (Q : Z → E) {n : ℕ} (x : Fin n → Z) (h : H) :=
  (n:ℝ)⁻¹ • ∑ i, (D.score h (x i) • Q (x i) - ∫ z, D.score h z • Q z ∂μ)

theorem inner_vectorDev {Q : Z → E} (hm : StronglyMeasurable Q)
    {b : ℝ} (hb : ∀ z, ‖Q z‖ ≤ b) {n : ℕ} (x : Fin n → Z) (h : H) (v : E) :
    inner ℝ v (vectorDev D μ Q x h) = deviation D μ (fun z => inner ℝ v (Q z)) x h := by
  have hi : Integrable (fun z => D.score h z • Q z) μ := by
    refine (integrable_const b).mono'
      ((D.score_meas h).stronglyMeasurable.smul hm).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.score_bound _ _)).trans (hb _)
  rw [vectorDev, real_inner_smul_right, inner_sum, inv_mul_eq_div, deviation]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sub_right, real_inner_smul_right, ← integral_inner hi]
  simp only [center, weighted, id_eq, real_inner_smul_right, mul_comm (D.score h _)]

theorem vector_of_scalar {Q : Z → E} (hm : StronglyMeasurable Q)
    {b : ℝ} (hb : ∀ z, ‖Q z‖ ≤ b) (S : Set H) {n : ℕ} (hn : 0 < n)
    (hl : 1 ≤ (finrank ℝ E:ℝ)) {A q t : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ t)
    (h : ∀ u ≥ 1, ∀ v : E, ‖v‖ = 1 →
      (iid μ n).real {x | ∃ f ∈ S, A * (Net.fluctuation n (finrank ℝ E) u +
        scalarRate q n (finrank ℝ E)) < |deviation D μ (fun z => inner ℝ v (Q z)) x f|} ≤
        exp (-u)) :
    (iid μ n).real {x | ∃ f ∈ S, 30*A * (Net.fluctuation n (finrank ℝ E) (finrank ℝ E+t) +
      vectorRate q n (finrank ℝ E)) < ‖vectorDev D μ Q x f‖} ≤ exp (-t) := by
  let L := (finrank ℝ E:ℝ)
  let G := fun (x : Fin n → Z) (f : S) => vectorDev D μ Q x f.val
  have hu : ∀ u ≥ 1, ∀ v : E, ‖v‖ = 1 →
      (iid μ n).real {x | ∃ f, A * (Net.fluctuation n L u + scalarRate q n L) <
        |inner ℝ v (G x f)|} ≤ exp (-u) := by
    intro u h1 v hv
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h u h1 v hv)
    rintro x ⟨f,hf⟩
    unfold G at hf
    rw [inner_vectorDev D μ hm hb] at hf
    exact ⟨_, f.property, hf⟩
  have htail := Net.vector_tail (iid μ n) G ht (by positivity : (0:ℝ)<n)
    ha (scalarRate_nonneg q hn L) hu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans htail
  rintro x ⟨f,hf,ht'⟩
  refine ⟨⟨f,hf⟩,lt_of_le_of_lt ?_ ht'⟩
  have hle := absorb_rate hn hl (zero_le_one.trans ht) q
  unfold L
  nlinarith [mul_le_mul_of_nonneg_left hle ha]

end AHT.Empirical
