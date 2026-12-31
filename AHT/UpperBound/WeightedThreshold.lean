import AHT.UpperBound.VectorRate

/-! Lemma B.7. The effective entropy exponent for logarithmic entropy
is 1/2. The exponent occurring in the conclusion is still zero. -/
open MeasureTheory Filter Real Module
noncomputable section
namespace AHT.Empirical
universe u w
variable {H : Type*} {X : Type w} {W : Type*} {Z : Type u} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Z] (D : Design H X W Z)

def powerIndex (q : ℝ) := if q = 0 then (1:ℝ)/2 else q

def entropyConstant (q C : ℝ) := if q = 0 then C * (1 + 1 / ((1:ℝ)/2)) else C

def sieveEntropy (S : Set H) (C q : ℝ) : Prop :=
  if q = 0 then ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : Power.Cover (D.eval '' S) ε,
    log (Fintype.card c.Index) ≤ C * log (exp 1 / ε)
  else Power.entropy (D.eval '' S) C q

theorem effective_entropy {S : Set H} {C q : ℝ} (hc : 0 ≤ C) (h : sieveEntropy D S C q) :
    Power.entropy (D.eval '' S) (entropyConstant q C) (powerIndex q) := by
  by_cases he : q = 0
  · simp only [sieveEntropy, entropyConstant, powerIndex, if_pos he] at *
    exact Power.log_entropy_as_power hc (by norm_num) h
  · simpa only [sieveEntropy, entropyConstant, powerIndex, if_neg he] using h

theorem scalar_powerIndex (q n L : ℝ) : scalarRate (powerIndex q) n L = scalarRate q n L := by
  unfold powerIndex
  split
  · next h => subst q; norm_num [scalarRate, correction]
  · rfl

/-- Explicit formulation of both conclusions. All n, all deterministic
weights and the law are quantified after the constant. The event with
an existential h is the complement of the simultaneous bound. -/
def thresholdResult (S₀ : Set H) (q B C₀ A : ℝ) : Prop :=
  ∀ (μ : Measure Z) [IsProbabilityMeasure μ] (_ : D.ConditionalDensity μ B),
  ∀ S ⊆ S₀, Power.PointwiseMeasurable (D.score '' S) →
  ∀ (L : ℕ), 1 ≤ L →
  ∀ Q : Z → EuclideanSpace ℝ (Fin L), StronglyMeasurable[D.info] Q →
    (∀ z, ‖Q z‖ ≤ C₀*√L) →
    (∀ v, (∫ z, (inner ℝ v (Q z))^2 ∂μ) = ‖v‖^2) →
  ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
    (∀ v, ‖v‖ = 1 →
      (iid μ n).real {x | ∃ h ∈ S, A * (Net.fluctuation n L t + scalarRate q n L) <
        |deviation D μ (fun z => inner ℝ v (Q z)) x h|} ≤ exp (-t)) ∧
    (iid μ n).real {x | ∃ h ∈ S, 30*A * (Net.fluctuation n L (L+t) + vectorRate q n L) <
        ‖vectorDev D μ Q x h‖} ≤ exp (-t)

theorem weighted_threshold {S₀ : Set H} {q B C C₀ : ℝ}
    (hq : 0 ≤ q) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : sieveEntropy D S₀ C q)
    (bo : Bousquet Z ℕ)
    (han₁ : HanOne.{u,0} (powerIndex q)
      (max 1 (entropyConstant q C * (B+1)^(powerIndex q))))
    (vdw : VanDerVaartWellner.{u,0}) :
    ∃ A : ℝ, 0 < A ∧ thresholdResult D S₀ q B C₀ A := by
  have hp : 0 ≤ powerIndex q := by unfold powerIndex; split <;> linarith
  have ht : 0 ≤ entropyConstant q C := by unfold entropyConstant; split <;> positivity
  obtain ⟨K,hk,h⟩ := conditional_product_bound.{u,0,w,_,_} (H := H) (W := W)
    hp hb ht han₁ vdw
  let C' := max 1 C₀
  have hc' : 1 ≤ C' := le_max_left _ _
  let A := thresholdConstant K (powerIndex q) C'
  have ha : 0 < A := thresholdConstant_pos hk hc' _
  refine ⟨A, ha, ?_⟩
  intro μ _ F S hS hs L hl Q hm hu hv n hn t ht'
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  let E := EuclideanSpace ℝ (Fin L)
  have hd : finrank ℝ E = L := by simp [E]
  have scalar (s : ℝ) (hs' : 1 ≤ s) (v : E) (hunit : ‖v‖ = 1) :
      (iid μ n).real {x | ∃ f ∈ S, A * (Net.fluctuation n L s + scalarRate q n L) <
        |deviation D μ (fun z => inner ℝ v (Q z)) x f|} ≤ exp (-s) := by
    rcases S.eq_empty_or_nonempty with hzero | hne
    · simp [hzero, Real.exp_nonneg]
    have hr : Measurable[D.info] (fun z => inner ℝ v (Q z)) :=
      (stronglyMeasurable_const.inner hm).measurable
    have hr' (z : Z) : |inner ℝ v (Q z)| ≤ C' * √L := by
      apply (abs_real_inner_le_norm _ _).trans
      rw [hunit, one_mul]
      exact (hu z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
    have hiso : ∫ z, (inner ℝ v (Q z))^2 ∂μ = 1 := by rw [hv, hunit, one_pow]
    rw [← scalar_powerIndex q]
    apply scalar_tail D μ hne hs bo (hr.mono D.info_le le_rfl) hr' hiso hc' hL hk hn
      (zero_le_one.trans hs')
    intro f hf
    have hy : Set.range (D.eval ∘ f) ⊆ D.eval '' S₀ := by
      rintro _ ⟨i,rfl⟩
      exact ⟨f i,hS (hf i),rfl⟩
    exact h Z μ X D F ℕ f (Power.entropy_mono (effective_entropy D hc he) hy) _ hr
  refine ⟨scalar t ht', ?_⟩
  have hd' : 1 ≤ (finrank ℝ E:ℝ) := by rw [hd]; exact hL
  have hu' := vector_of_scalar D μ (hm.mono D.info_le) hu S hn hd' ha.le ht' (q := q)
  rw [hd] at hu'
  exact hu' scalar

end AHT.Empirical
