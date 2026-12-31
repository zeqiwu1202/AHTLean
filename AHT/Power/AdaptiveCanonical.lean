import AHT.Power.CanonicalFailure

/-!
# Lemma B.16, the negative part of the canonical statistic

The convergence is uniform in all laws satisfying the model, and hence
over the stated alternatives. The terminal choices are made separately
on the two sides of the entropy exponent q=1, including q=1 on the
rough side. All three terms in the adaptive separation rate are retained.
-/

namespace AHT.Power
noncomputable section
open Real Filter MeasureTheory Blocks
open scoped RealInnerProductSpace

universe u
variable {I X W : Type*} {Z : Type u}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {S₀ : Set I} {B C C₀ c D₀ K : ℝ}

def canonicalEvent {μ : Measure Z} [IsProbabilityMeasure μ]
    (F : D.ConditionalDensity μ B) (S : Set I) {J : ℕ} (Q : W → Vec J) (n : ℕ) (r : ℝ) :=
  {z : Fin n → Z | ∀ i ∈ S, max (-(statistic F Q (normalizer D.τ J) z (D.eval i))) 0 ≤ r}

theorem failure_mono {μ : Measure Z} [IsProbabilityMeasure μ]
    (F : D.ConditionalDensity μ B) (S : Set I) {J : ℕ} (Q : W → Vec J)
    (n : ℕ) {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) :
    (canonicalEvent F S Q n r)ᶜ ⊆ lowerFailure D F S Q n t := by
  intro z hz
  by_contra h
  apply hz
  intro i hi
  exact max_le (le_of_not_gt fun hbad => h ⟨⟨D.eval i,Set.mem_image_of_mem _ hi⟩,
    ht.trans_lt hbad⟩) hr.le

def absoluteEvent {μ : Measure Z} [IsProbabilityMeasure μ]
    (F : D.ConditionalDensity μ B) (S : Set I) {J : ℕ} (Q : W → Vec J) (n : ℕ) (r : ℝ) :=
  {z : Fin n → Z | ∀ i ∈ S, |statistic F Q (normalizer D.τ J) z (D.eval i)| ≤ r}

/-- The stronger intermediate conclusion of the rough branch of B.16,
including the boundary q=1. All sieve functions share the same event. -/
theorem rough_absolute_vanish (V : Parameters.InstrumentCount) {P : Parameters} {J : ℕ → ℕ}
    (hr : 1 ≤ P.q) (hj : P.grid J) (hD : 0 < D₀) (hC : 1 ≤ C₀) (hk : 0 < K) (hb : 0 ≤ B)
    (h : canonicalUniform D S₀ B C₀ P.q c D₀ K)
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∀ᶠ n in atTop, ∀ (μ : Measure Z) [IsProbabilityMeasure μ] (F : D.ConditionalDensity μ B),
    ∀ S ⊆ S₀, PointwiseMeasurable (D.score '' S) →
    ∀ Q : W → Vec (J n), StronglyMeasurable Q → (∀ w, ‖Q w‖ ≤ C₀*√(J n)) →
      (∀ v, (∫ z, ⟪v,Q (D.w z)⟫^2 ∂μ) = ‖v‖^2) →
      Source D μ Q C₀ (V.count (J n)) →
      (Empirical.iid μ n).real (absoluteEvent F S Q n (ζ*P.value J n))ᶜ ≤ ε := by
  have hp := Parameters.rough_parameters V hj hr D₀ K C₀ B c D.τ hD hk hC hb D.level hε hζ
  filter_upwards [hp,hj.pos,eventually_ge_atTop (2:ℕ)] with n hn hJ hn'
  obtain ⟨L,t,s,u,ht,hs,hu,hth,hp'⟩ := hn
  intro μ _ F S hS hm Q hQ hg hi hsrc
  rcases S.eq_empty_or_nonempty with hzero | hne
  · simpa [absoluteEvent,hzero] using hε.le
  have he := (h μ F S hS hne hm _ hJ Q hQ hg hi _ (hJ.trans (V.extra _ hJ).le) hsrc n hn' L s u hs (zero_le_one.trans hu)).1 hr hu t ht
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (he.trans hp')
  intro z hz
  by_contra H
  apply hz
  intro i hi'
  exact le_of_not_gt fun hbad => H ⟨⟨D.eval i,Set.mem_image_of_mem _ hi'⟩,hth.trans_lt hbad⟩

theorem canonical_vanish (V : Parameters.InstrumentCount) {P : Parameters} {J : ℕ → ℕ}
    (hj : P.grid J) (hD : 0 < D₀) (hC : 1 ≤ C₀) (hk : 0 < K) (hb : 0 ≤ B)
    (h : canonicalUniform D S₀ B C₀ P.q c D₀ K)
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∀ᶠ n in atTop, ∀ (μ : Measure Z) [IsProbabilityMeasure μ] (F : D.ConditionalDensity μ B),
    ∀ S ⊆ S₀, PointwiseMeasurable (D.score '' S) →
    ∀ Q : W → Vec (J n), StronglyMeasurable Q → (∀ w, ‖Q w‖ ≤ C₀*√(J n)) →
      (∀ v, (∫ z, ⟪v,Q (D.w z)⟫^2 ∂μ) = ‖v‖^2) →
      Source D μ Q C₀ (V.count (J n)) →
      (Empirical.iid μ n).real (canonicalEvent F S Q n (ζ*P.value J n))ᶜ ≤ ε := by
  rcases lt_or_ge P.q 1 with hs | hr
  · have hp := Parameters.smooth_parameters V hj hs D₀ K C₀ B c D.τ
      hk hC hb D.level hε hζ
    filter_upwards [hp,hj.pos,hj.target_pos,eventually_ge_atTop (2:ℕ)] with n hn hJ hv hn'
    obtain ⟨L,x,s,u,hx,hs',hu,h₁,h₂,ht,hp'⟩ := hn
    intro μ _ F S hS hm Q hQ hg hi hsrc
    rcases S.eq_empty_or_nonempty with hzero | hne
    · simpa [canonicalEvent,hzero] using hε.le
    have he := (h μ F S hS hne hm _ hJ Q hQ hg hi _ (hJ.trans (V.extra _ hJ).le) hsrc n hn' L s u hs' hu).2 hs x hx h₁ h₂
    exact (measureReal_mono (failure_mono F S Q n (mul_pos hζ hv) ht)
      (measure_ne_top _ _)).trans (he.trans hp')
  · filter_upwards [rough_absolute_vanish V hr hj hD hC hk hb h hε hζ,hj.target_pos] with n hn hv
    intro μ _ F S hS hm Q hQ hg hi hsrc
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hn μ F S hS hm Q hQ hg hi hsrc)
    apply Set.compl_subset_compl.mpr
    intro z hz i hi'
    exact max_le ((neg_le_abs _).trans (hz i hi')) (mul_pos hζ hv).le

def powers {s w : ℝ} (hw : 3/4 < w) (hs : w < s) : Parameters where
  q := 1/s
  v := 1/w
  hq := by have : 0 < s := by linarith
           positivity
  hqv := one_div_lt_one_div_of_lt (by linarith) hs
  hv := (div_lt_iff₀ (by linarith : 0 < w)).mpr (by linarith)

theorem adaptive_canonical {P : Type*} (D : Design I X W Z)
    (M : Problem P Z) (F : ∀ p, D.ConditionalDensity (M.law p : Measure Z) B)
    {s w : ℝ} (hw : 3/4 < w) (hs : w < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₀ : 1 ≤ C₀) (he : entropy (D.eval '' S₀) C (1/s))
    (S : ℕ → P → Set I) (hS : ∀ᶠ n in atTop, ∀ p, S n p ⊆ S₀ ∧
      PointwiseMeasurable (D.score '' (S n p)))
    (J : ℕ → ℕ) (hJ : ∀ᶠ n : ℕ in atTop, rate n s w ^ (-(1/w)) ≤ J n ∧
      (J n : ℝ) ≤ 2 * rate n s w ^ (-(1/w)))
    (V : Parameters.InstrumentCount) (Q : ∀ n : ℕ, P → W → Vec (J n))
    (hQ : ∀ᶠ n in atTop, ∀ p, StronglyMeasurable (Q n p) ∧
      (∀ y, ‖Q n p y‖ ≤ C₀*√(J n)) ∧
      (∀ v, (∫ z, ⟪v,Q n p (D.w z)⟫^2 ∂(M.law p : Measure Z)) = ‖v‖^2))
    (hsrc : ∀ n p, Source D (M.law p : Measure Z) (Q n p) C₀ (V.count (J n)))
    (bo : Empirical.Bousquet Z ℕ) (han₁ : ∀ a : ℝ, 1 ≤ a → Empirical.HanOne.{u,0} (1/s) a)
    (vdw : Empirical.VanDerVaartWellner.{u,0})
    (gn : ∀ n : ℕ, GineNickl (Fin n → Z) ((X × W) × ℝ) c) :
    ∀ (δ : ℕ → ℝ), ∀ ζ > (0:ℝ), M.high (fun n => M.alternative (δ n))
      (fun n p => canonicalEvent (F p) (S n p) (Q n p) n (ζ*(n * rate n s w ^ 2 / √(J n)))) := by
  let R := powers hw hs
  have hδ (n : ℕ) : R.δ n = rate n s w := by
    simp only [Parameters.δ,R,powers,one_div,inv_inv]
  have hg : R.grid J := by
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hJ] with n hn
    rw [hδ,one_mul,mul_one]
    exact hn
  obtain ⟨D₀,K,hD,hk,hu⟩ := canonical_uniform D R.hq hB hC h₀ he bo han₁ vdw gn
  intro δ ζ hζ ε hε
  filter_upwards [canonical_vanish V hg hD h₀ hk hB hu hε hζ,hS,hQ] with n hn hS' hQ'
  intro p _
  obtain ⟨hm,hb,hv⟩ := hQ' p
  have hh := hn _ (F p) _ (hS' p).1 (hS' p).2 _ hm hb hv (hsrc n p)
  rw [Parameters.value,hδ] at hh
  exact hh

end
end AHT.Power
