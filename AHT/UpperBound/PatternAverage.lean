import AHT.Core.Selection
import AHT.UpperBound.Counts
import AHT.UpperBound.Concentration

/-! Condition first on the pattern, then on the sample count. Identities
are proved on the original sample, also when a cell has zero probability. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace AHT.Selection
open Empirical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {E : Set Ω}

omit [IsProbabilityMeasure μ] in
theorem by_pattern (hE : MeasurableSet E) {f : (Fin n → Ω) → ℝ} (hf : Integrable f (iid μ n)) :
    ∫ x, f x ∂iid μ n =
      ∑ s : Finset (Fin n), ∫ x in pattern E s, f x ∂iid μ n := by
  classical
  have he (x : Fin n → Ω) :
      (∑ s : Finset (Fin n), (pattern E s).indicator f x) = f x := by
    let a := Finset.univ.filter (fun i => x i ∈ E)
    have ha : x ∈ pattern E a := (mem_pattern a x).mpr (by simp [a])
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a), indicator_of_mem ha]
    intro s _ hs
    apply indicator_of_notMem
    intro hx
    exact hs (Finset.ext fun i => ((mem_pattern s x).mp hx i).symm.trans ((mem_pattern a x).mp ha i))
  have hi (s : Finset (Fin n)) (_ : s ∈ Finset.univ) :=
    hf.indicator (pattern_meas s hE)
  simp_rw [← integral_indicator (pattern_meas _ hE)]
  rw [← integral_finsetSum _ hi]
  simp_rw [he]

theorem setIntegral_by_cond {S : Set Ω} (hp : μ S ≠ 0) (f : Ω → ℝ) :
    ∫ x in S, f x ∂μ = μ.real S * ∫ x, f x ∂cond μ S := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc,
    Measure.real, mul_inv_cancel₀, one_mul]
  exact ENNReal.toReal_ne_zero.mpr ⟨hp, measure_ne_top _ _⟩

variable {I : Type*} {f : I → Ω → ℝ} {s : Finset (Fin n)} {x : Fin n → Ω}

omit [MeasurableSpace Ω] in
theorem sum_selected (hx : x ∈ pattern E s) {g : Ω → ℝ} (hg : ∀ z ∉ E, g z = 0) :
    (∑ i, g (x i)) = ∑ j, g (extract s x j) := by
  have he : ∑ i, g (x i) = ∑ i ∈ s, g (x i) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      hg _ (fun he => hi (((mem_pattern s x).mp hx i).mp he))
  rw [he, ← Finset.sum_attach]
  exact ((order s).sum_comp (fun i => g (x i))).symm

omit [MeasurableSpace Ω] in
theorem count_selected (hx : x ∈ pattern E s) : Dyadic.count E n x = s.card := by
  have he (j : Fin s.card) : E.indicator (1 : Ω → ℝ) (extract s x j) = 1 :=
    indicator_of_mem (((mem_pattern s x).mp hx _).mpr (order s j).property) _
  unfold Dyadic.count
  rw [sum_selected hx (fun _ h => indicator_of_notMem h _)]
  simp [he]

def counted (E : Set Ω) (n m : ℕ) := {x | Dyadic.count E n x = m}

omit [IsProbabilityMeasure μ] in
theorem count_partition (hE : MeasurableSet E) {g : (Fin n → Ω) → ℝ}
    (hg : Integrable g (iid μ n)) :
    (∫ x, g x ∂iid μ n) =
      ∑ m ∈ Finset.range (n+1), ∫ x in counted E n m, g x ∂iid μ n := by
  classical
  have hm (m) : MeasurableSet (counted E n m) :=
    measurableSet_eq_fun (Dyadic.count_meas E n hE) measurable_const
  have ht (x) : (∑ m ∈ Finset.range (n+1), (counted E n m).indicator g x) = g x := by
    let a := Finset.univ.filter (fun i => x i ∈ E)
    have ha : x ∈ pattern E a := (mem_pattern a x).mpr (by simp [a])
    have hh : x ∈ counted E n a.card := count_selected ha
    have hle : a.card ≤ n := by simpa using Finset.card_le_univ a
    rw [Finset.sum_eq_single_of_mem a.card (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)),
      indicator_of_mem hh]
    intro m _ hne
    apply indicator_of_notMem
    intro hx
    exact hne (Nat.cast_injective (R := ℝ) (hx.symm.trans (count_selected ha)))
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ (fun m _ => hg.indicator (hm m))]
  simp_rw [ht]

theorem sample_average (hE : MeasurableSet E)
    {f g : (Fin n → Ω) → ℝ} (hf : Integrable f (iid μ n)) (hg : Integrable g (iid μ n))
    (h : ∀ s : Finset (Fin n), iid μ n (pattern E s) ≠ 0 →
      (∫ x, f x ∂cond (iid μ n) (pattern E s)) ≤
      (∫ x, g x ∂cond (iid μ n) (pattern E s))) :
    (∫ x, f x ∂iid μ n) ≤ ∫ x, g x ∂iid μ n := by
  have comparison (m : ℕ) (hp : iid μ n (counted E n m) ≠ 0) :
      (∫ x, f x ∂cond (iid μ n) (counted E n m)) ≤
      (∫ x, g x ∂cond (iid μ n) (counted E n m)) := by
    have hm : MeasurableSet (counted E n m) :=
      measurableSet_eq_fun (Dyadic.count_meas E n hE) measurable_const
    have hv : 0 < (iid μ n).real (counted E n m) :=
      ENNReal.toReal_pos hp (measure_ne_top _ _)
    rw [←mul_le_mul_iff_right₀ hv,←setIntegral_by_cond hp,←setIntegral_by_cond hp,
      ←integral_indicator hm,←integral_indicator hm,
      by_pattern hE (hf.indicator hm),by_pattern hE (hg.indicator hm)]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : iid μ n (pattern E s) = 0
    · simp [Measure.restrict_eq_zero.mpr hs]
    have hmem (x) (hx : x ∈ pattern E s) : x ∈ counted E n m ↔ s.card = m := by
      change Dyadic.count E n x = (m:ℝ) ↔ _
      rw [count_selected hx,Nat.cast_inj]
    by_cases hc : s.card = m
    · rw [setIntegral_congr_fun (pattern_meas s hE)
          (show Set.EqOn ((counted E n m).indicator f) f (pattern E s) from
            fun x hx => indicator_of_mem ((hmem x hx).mpr hc) _),
        setIntegral_congr_fun (pattern_meas s hE)
          (show Set.EqOn ((counted E n m).indicator g) g (pattern E s) from
            fun x hx => indicator_of_mem ((hmem x hx).mpr hc) _),
        setIntegral_by_cond hs f, setIntegral_by_cond hs g]
      exact mul_le_mul_of_nonneg_left (h s hs) measureReal_nonneg
    · apply le_of_eq
      apply setIntegral_congr_fun (pattern_meas s hE)
      intro x hx
      rw [indicator_of_notMem (mt (hmem x hx).mp hc),indicator_of_notMem (mt (hmem x hx).mp hc)]
  rw [count_partition hE hf,count_partition hE hg]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hp : iid μ n (counted E n m) = 0
  · simp [Measure.restrict_eq_zero.mpr hp]
  rw [setIntegral_by_cond hp f,setIntegral_by_cond hp g]
  exact mul_le_mul_of_nonneg_left (comparison m hp) measureReal_nonneg

theorem selected_expectation [Countable I] (hE : MeasurableSet E)
    (hp : iid μ n (pattern E s) ≠ 0) (hm : ∀ i, Measurable (f i))
    (hz : ∀ i z, z ∉ E → f i z = 0) :
    ∫ x, supSum f n x ∂cond (iid μ n) (pattern E s) =
    ∫ y, supSum f s.card y ∂iid (cond μ E) s.card := by
  have h := extract_law μ s hE hp
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (supSum_meas hm _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x ∂cond (iid μ n) (pattern E s), x ∈ pattern E s from
    (Measure.ae_smul_measure (ae_restrict_mem (μ := iid μ n) (pattern_meas s hE)) ((iid μ n (pattern E s))⁻¹))] with x hx
  unfold supSum
  exact iSup_congr fun i => congrArg _ (sum_selected hx (hz i))


/-- Includes the empty selection. The one-cell bound only needs to be
proved for positive cell mass and positive selected sample size. -/
theorem average_power [Countable I] [Nonempty I] (hE : MeasurableSet E)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i z, |f i z| ≤ 1)
    (hz : ∀ i z, z ∉ E → f i z = 0) {p C : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ C)
    (h : μ E ≠ 0 → ∀ m : ℕ, 0 < m → m ≤ n →
      (∫ y, supSum f m y ∂iid (cond μ E) m) ≤ C * (m:ℝ)^p) :
    (∫ x, supSum f n x ∂iid μ n) ≤ C * ((n:ℝ) * μ.real E)^p := by
  let g (x : Fin n → Ω) := C * (Dyadic.count E n x)^p
  have hi : Integrable g (iid μ n) := by
    have hg : Measurable g := measurable_const.mul ((Dyadic.count_meas E n hE).pow_const p)
    refine (integrable_const (C * (n:ℝ)^p)).mono' hg.aestronglyMeasurable ?_
    filter_upwards with x
    unfold g
    obtain ⟨hl, hu⟩ := Dyadic.count_mem E n x
    rw [Real.norm_of_nonneg (mul_nonneg hc (Real.rpow_nonneg hl _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl hu hp.le) hc
  have hj : (∫ x, g x ∂iid μ n) ≤ C * ((n:ℝ) * μ.real E)^p := by
    unfold g
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Dyadic.expected_count_pow E n μ hE hp.le hp') hc
  refine le_trans (sample_average hE (supSum_integrable hm hb n _) hi ?_) hj
  intro s hs
  haveI := cond_isProbabilityMeasure hs
  have he : g =ᵐ[cond (iid μ n) (pattern E s)] fun _ => C * (s.card:ℝ)^p := by
    apply Measure.ae_smul_measure (μ := (iid μ n).restrict (pattern E s))
    filter_upwards [ae_restrict_mem (pattern_meas s hE)] with x hx
    exact congrArg (fun t : ℝ => C*t^p) (count_selected hx)
  rw [selected_expectation hE hs hm hz, integral_congr_ae he]
  simp only [integral_const, probReal_univ, one_smul]
  rcases Nat.eq_zero_or_pos s.card with hzero | hpos
  · rw [hzero]
    simp [supSum, Real.zero_rpow hp.ne']
  obtain ⟨i, hi'⟩ := Finset.card_pos.mp hpos
  have he' := choices_ne_zero μ s hs i
  rw [choices, if_pos hi'] at he'
  exact h he' _ hpos (by simpa using Finset.card_le_univ s)

end AHT.Selection
