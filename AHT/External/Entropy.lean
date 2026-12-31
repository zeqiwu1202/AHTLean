import AHT.External.Empirical

/-! Entropy on the one-cell partition of a class bounded by one. -/
open MeasureTheory Set Real
noncomputable section
namespace AHT.Empirical
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : I → Ω → ℝ}
    {a b c γ : ℝ}

theorem bracketBound.widen (h : bracketBound μ f 2 a c) (ha : 0 ≤ a) (hab : a ≤ b) :
    bracketBound μ f 2 b c := by
  obtain ⟨k,hk,hl,l,r,hw,hc⟩ := h
  refine ⟨k,hk,hl,l,r,fun j => ?_,hc⟩
  obtain ⟨hm,hm',hr,hi,hj⟩ := hw j
  exact ⟨hm,hm',hr,hi,hj.trans_le (rpow_le_rpow ha hab (by norm_num))⟩

theorem bracketBound.negClass (h : bracketBound μ f 2 a c) :
    bracketBound μ (fun i z => -f i z) 2 a c := by
  obtain ⟨k,hk,hl,l,r,hw,hc⟩ := h
  refine ⟨k,hk,hl,fun j z => -r j z,fun j z => -l j z,fun j => ?_,fun i => ?_⟩
  · obtain ⟨hm,hm',hr,hi,hj⟩ := hw j
    refine ⟨hm'.neg,hm.neg,fun z => neg_le_neg (hr z),?_,?_⟩
    · simpa only [neg_sub_neg] using hi
    · simpa only [neg_sub_neg] using hj
  · obtain ⟨j,hj⟩ := hc i
    exact ⟨j,fun z => ⟨neg_le_neg (hj z).2,neg_le_neg (hj z).1⟩⟩

private theorem lower (μ : Measure Ω) (f : I → Ω → ℝ) (a : ℝ) :
    BddBelow {b : ℝ | bracketBound μ f 2 a b} := by
  refine ⟨0,?_⟩
  rintro b ⟨k,hk,hl,_⟩
  exact (log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans hl

private theorem entropy_order (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∃ c, bracketBound μ f 2 a c) : logBracketing μ f b ≤ logBracketing μ f a := by
  apply le_csInf (show {c | bracketBound μ f 2 a c}.Nonempty from h)
  intro c hc
  exact csInf_le (lower μ f b) (bracketBound.widen hc ha hab)

theorem integral_floor (hγ : γ ≤ 1/2) {u : ℝ → ℝ} (hu : IntegrableOn u (Ioc γ 1) volume)
    (hl : ∀ ε ∈ Ioc γ 1, 1 ≤ u ε) : 1/2 ≤ ∫ ε in Ioc γ 1, u ε := by
  have h := setIntegral_mono_on (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne)
    hu measurableSet_Ioc hl
  rw [setIntegral_const,volume_real_Ioc_of_le (by linarith),smul_eq_mul] at h
  linarith

/-- The class has diameter at most two. On (1,2] the integrand is
bounded by its value at one, which is at most twice its integral on (γ,1]. -/
theorem entropy_two (hγ : γ ∈ Ioc (0:ℝ) (1/2)) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Ioc γ 1) volume) (hl : ∀ ε ∈ Ioc γ 1, 1 ≤ u ε)
    (he : ∀ ε ∈ Ioc γ 1, bracketBound μ f 2 ε ((u ε)^2)) :
    (∀ ε ∈ Ioc γ 2, ∃ b, bracketBound μ f 2 ε b) ∧
    IntegrableOn (fun ε => √(1 + logBracketing μ f ε)) (Ioc γ 2) volume ∧
    (∫ ε in Ioc γ 2, √(1 + logBracketing μ f ε)) ≤ 6 * ∫ ε in Ioc γ 1, u ε := by
  have h₁ : γ < 1 := by linarith [hγ.2]
  have hf (ε : ℝ) (hε : ε ∈ Ioc γ 2) : ∃ b, bracketBound μ f 2 ε b := by
    rcases le_total ε 1 with h|h
    · exact ⟨_,he ε ⟨hε.1,h⟩⟩
    · exact ⟨_,(he 1 ⟨h₁,le_rfl⟩).widen zero_le_one h⟩
  let H (ε : ℝ) := √(1 + logBracketing μ f ε)
  have hH : AntitoneOn H (Ioc γ 2) := by
    intro a ha b _ hab
    exact sqrt_le_sqrt (add_le_add_right (entropy_order (hγ.1.trans ha.1).le hab (hf a ha)) _)
  have hm : AEStronglyMeasurable H (volume.restrict (Ioc γ 2)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hH).aestronglyMeasurable
  have hs : Ioc γ 1 ⊆ Ioc γ (2:ℝ) := Ioc_subset_Ioc_right (by norm_num)
  have ht : Ioc 1 (2:ℝ) ⊆ Ioc γ 2 := Ioc_subset_Ioc_left h₁.le
  have hb (ε) (hε : ε ∈ Ioc γ 1) : H ε ≤ 2 * u ε := by
    have h := hl ε hε
    exact (sqrt_le_iff.mpr ⟨by linarith, by
      have ha : logBracketing μ f ε ≤ (u ε)^2 := csInf_le (lower μ f ε) (he ε hε)
      nlinarith⟩)
  have hA : IntegrableOn H (Ioc γ 1) volume := by
    refine Integrable.mono' (hu.const_mul 2) (hm.mono_measure (Measure.restrict_mono hs le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    rw [norm_of_nonneg (show 0 ≤ H ε from sqrt_nonneg _)]
    exact hb ε hε
  have h₀ : (1:ℝ) ∈ Ioc γ 2 := ⟨h₁,by norm_num⟩
  have hB (ε) (hε : ε ∈ Ioc 1 (2:ℝ)) := hH h₀ (ht hε) hε.1.le
  have hc : IntegrableOn (fun _ => H 1) (Ioc 1 (2:ℝ)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hD : IntegrableOn H (Ioc 1 2) volume := by
    refine Integrable.mono' hc (hm.mono_measure (Measure.restrict_mono ht le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    rw [norm_of_nonneg (show 0 ≤ H ε from sqrt_nonneg _)]
    exact hB ε hε
  have hU := setIntegral_mono_on hA (hu.const_mul 2) measurableSet_Ioc hb
  have hV := setIntegral_mono_on hD hc measurableSet_Ioc hB
  have hW := setIntegral_mono_on
    (integrableOn_const (C := H 1) measure_Ioc_lt_top.ne) hA measurableSet_Ioc
    (fun ε hε => hH (hs hε) h₀ hε.2)
  rw [integral_const_mul] at hU
  rw [setIntegral_const,volume_real_Ioc_of_le (by norm_num),smul_eq_mul] at hV
  rw [setIntegral_const,volume_real_Ioc_of_le h₁.le,smul_eq_mul] at hW
  refine ⟨hf,?_⟩
  change IntegrableOn H _ _ ∧ (∫ ε in Ioc γ 2, H ε) ≤ _
  rw [← Ioc_union_Ioc_eq_Ioc h₁.le (by norm_num : (1:ℝ) ≤ 2),integrableOn_union,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hA hD]
  exact ⟨⟨hA,hD⟩,by nlinarith [hγ.2,show 0 ≤ H 1 from sqrt_nonneg _]⟩

end AHT.Empirical
