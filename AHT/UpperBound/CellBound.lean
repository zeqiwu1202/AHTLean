import AHT.UpperBound.Han
import AHT.UpperBound.ConditionalCell

/-! Equation (weighted-threshold-conditional), for a product of m
observations of the conditional law and independent signs. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace AHT.Empirical
universe u v w

def cellScale (q m : ℝ) :=
  if 1 < q then m^(q/(q+1)) else correction q m * Real.sqrt m

theorem bracket_mono {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : I → Ω → ℝ} {p ε a b : ℝ}
    (h : bracketBound μ f p ε a) (hab : a ≤ b) : bracketBound μ f p ε b := by
  obtain ⟨k,hk,he,hc⟩ := h
  exact ⟨k,hk,he.trans hab,hc⟩

/-- Constants are chosen before the cell, the conditional law, the
finite or countable subclass, and m. -/
theorem han_signed {q B C : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (han₁ : HanOne.{u,v} q (max 1 (C*(B+1)^q))) (vdw : VanDerVaartWellner.{u,v}) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (I : Type v) [Countable I] [Nonempty I]
      (X : Type w) [MeasurableSpace X] (A : Signed Ω X) (f : I → X → ℝ),
      A.stripBound μ B → Power.entropy (Set.range f) C q →
      (∀ i, Measurable (f i)) → (∀ i, ∫ z, A.score (f i) z ∂μ = 0) →
      ∀ m : ℕ, 0 < m → (∫ x, supSum (fun i => A.score (f i)) m x ∂iid μ m) ≤ K * cellScale q m := by
  let L := max 1 (C*(B+1)^q)
  have hl : 1 ≤ L := le_max_left _ _
  have he : C*(B+1)^q ≤ L := le_max_right _ _
  by_cases hq' : 1 < q
  · obtain ⟨K, hk, h⟩ := han_rough han₁ hq' hl
    refine ⟨K, hk, ?_⟩
    intro Ω _ μ _ I _ _ X _ A f hs hy hm hz m hn
    rw [cellScale, if_pos hq']
    apply h Ω μ I _ (fun i => A.meas (hm i)) (fun i => A.score_abs _) hz _ m hn
    intro ε hp
    have h' := A.entropy_transfer μ f hb hc hs hy (by norm_num : (0:ℝ) < 1) hp
    rw [neg_mul, one_mul] at h'
    exact bracket_mono h' (mul_le_mul_of_nonneg_right he (by positivity))
  · obtain ⟨K, hk, h⟩ := han_smooth vdw hq (le_of_not_gt hq') hl
    refine ⟨K, hk, ?_⟩
    intro Ω _ μ _ I _ _ X _ A f hs hy hm hz m hn
    rw [cellScale, if_neg hq', ← mul_assoc]
    apply h Ω μ I _ (fun i => A.meas (hm i)) (fun i => A.score_abs _) hz _ m hn
    intro ε hp
    exact bracket_mono (A.entropy_transfer μ f hb hc hs hy (by norm_num) hp.1)
      (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp.1.le _))

variable {H X W : Type*} {Z : Type u} {I : Type v} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Z] (D : Design H X W Z)

def weightedScore (r : Z → ℝ) (f : I → H) (i : I) (u : Z × Bool) :=
  sign u.2 * r u.1 * D.score (f i) u.1

theorem weightedScore_eq (r : Z → ℝ) (hr : Measurable r) (f : I → H) (j : ℕ) :
    weightedScore D (Dyadic.weight r j) f =
    fun i => (signedCell D r hr j).score (D.eval (f i)) := by
  funext i u
  by_cases h : D.Y u.1 ≤ D.eval (f i) (D.x u.1) <;>
    simp [weightedScore, Design.score, Design.below, signedCell, Signed.score, h]


/-- The law μ and the cell index are universally quantified *inside*
the uniform constant. The zero-mass case contributes no selected data. -/
theorem conditional_product_bound {q B C : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (han₁ : HanOne.{u,v} q (max 1 (C*(B+1)^q))) (vdw : VanDerVaartWellner.{u,v}) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : Type u) [MeasurableSpace Z] (μ : Measure Z)
      [IsProbabilityMeasure μ] (X : Type w) [MeasurableSpace X]
      (D : Design H X W Z) (_ : D.ConditionalDensity μ B)
      (I : Type v) [Countable I] [Nonempty I] (f : I → H),
      Power.entropy (Set.range (D.eval ∘ f)) C q →
      ∀ r : Z → ℝ, Measurable[D.info] r →
      ∀ j : ℕ, μ (Dyadic.cell r j) ≠ 0 → ∀ m : ℕ, 0 < m →
      (∫ x, supSum (weightedScore D (Dyadic.weight r j) f) m x
        ∂iid ((cond μ (Dyadic.cell r j)).prod coin) m) ≤ K * cellScale q m := by
  obtain ⟨K,hk,hu⟩ := han_signed.{u,v,w} hq hb hc han₁ vdw
  refine ⟨K,hk,?_⟩
  intro Z _ μ _ X _ D F I _ _ f he r hr j hj m hm
  haveI := cond_isProbabilityMeasure hj
  have hr' := hr.mono D.info_le le_rfl
  rw [weightedScore_eq D r hr' f j]
  exact hu _ _ I X (signedCell D r hr' j) (D.eval ∘ f) (signedCell_strip D F hb hr j hj)
    he (fun i => D.eval_meas (f i)) (fun i => signedCell_zero D r hr' j _) m hm

end AHT.Empirical
