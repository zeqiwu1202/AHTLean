import AHT.Power.CanonicalBounds

/-!
# B.16 with explicit deterministic error and probability functions

The constants are selected before the law and dimension. Neither a
single-pair inequality nor an empirical-process mean bound is assumed
for the paper's function class.
-/

namespace AHT.Power
noncomputable section
open MeasureTheory Blocks Empirical Real
open scoped RealInnerProductSpace

universe u
variable {I X W : Type*} {Z : Type u}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  (D : Design I X W Z) {S₀ : Set I} {B C C₀ c q : ℝ}

def normalizer (τ : ℝ) (J : ℕ) := τ*(1-τ)*√J

def lowerFailure {μ : Measure Z} [IsProbabilityMeasure μ]
    (F : D.ConditionalDensity μ B) (S : Set I) {J : ℕ} (Q : W → Vec J) (n : ℕ) (a : ℝ) :=
  negativeBad (statistic (n := n) F Q (normalizer D.τ J)) (D.eval '' S) a

def absoluteFailure {μ : Measure Z} [IsProbabilityMeasure μ]
    (F : D.ConditionalDensity μ B) (S : Set I) {J : ℕ} (Q : W → Vec J) (n : ℕ) (a : ℝ) :=
  absoluteBad (statistic (n := n) F Q (normalizer D.τ J)) (D.eval '' S) a

def canonicalUniform (S₀ : Set I) (B C₀ q c D₀ K : ℝ) : Prop :=
  ∀ (μ : Measure Z) [IsProbabilityMeasure μ] (F : D.ConditionalDensity μ B),
  ∀ S ⊆ S₀, S.Nonempty → PointwiseMeasurable (D.score '' S) →
  ∀ (J : ℕ), 1 ≤ J → ∀ Q : W → Vec J, StronglyMeasurable Q →
    (∀ w, ‖Q w‖ ≤ C₀*√J) → (∀ v, (∫ z, ⟪v,Q (D.w z)⟫^2 ∂μ) = ‖v‖^2) →
  ∀ k : ℕ, 1 ≤ k → Source D μ Q C₀ k →
  ∀ (n : ℕ), 2 ≤ n → ∀ L : ℕ, ∀ s u : ℝ, 0 ≤ s → 0 ≤ u →
    (1 ≤ q → 1 ≤ u → ∀ t : ℝ, 0 < t → (iid μ n).real (absoluteFailure D F S Q n
      (roughThreshold K C₀ q B c (normalizer D.τ J) n J k L t s u)) ≤
        roughProb B D₀ q n J L t s u) ∧
    (q < 1 → ∀ x : ℝ, 0 < x → edgeCoeff D₀ q x * eta L ^ (-q) ≤ J →
      J * (edgeCoeff D₀ q x * eta L ^ (-q)) ≤ n →
      (iid μ n).real (lowerFailure D F S Q n
        (smoothThreshold D₀ K C₀ q B c (normalizer D.τ J) n J k L x s u)) ≤
        smoothProb B D₀ C₀ q (normalizer D.τ J) n J L x s u)

theorem canonical_uniform (hq : 0 < q) (hB : 0 ≤ B) (hc : 0 ≤ C) (h₀ : 1 ≤ C₀)
    (he : entropy (D.eval '' S₀) C q)
    (bo : Bousquet Z ℕ) (han₁ : ∀ a : ℝ, 1 ≤ a → HanOne.{u,0} q a)
    (vdw : VanDerVaartWellner.{u,0}) (gn : ∀ n : ℕ, GineNickl (Fin n → Z) ((X × W) × ℝ) c) :
    ∃ D₀ K : ℝ, 0 < D₀ ∧ 0 < K ∧ canonicalUniform D S₀ B C₀ q c D₀ K := by
  obtain ⟨D₀,hD,build⟩ := nested_brackets hc hq he
  obtain ⟨K,hk,hcell⟩ := uniform_cell (expanded D) hB hq hD.le (han₁ _ (le_max_left _ _)) vdw
  refine ⟨D₀,K,hD,hk,?_⟩
  intro μ _ F S hS hne hs J hj Q hm hg hv k hk' hsrc n hn L s u hs' hu
  obtain ⟨A,ht,he'⟩ := build (D.eval '' S) (hne.image _) (Set.image_mono hS)
  have h : Data μ A Q C₀ K q :=
    ⟨h₀,hk,hj,hne,hs,hm,hg,hv,bo,
      hcell μ (expandedDensity F) _ (by rw [expanded_image A]; exact he')⟩
  obtain ⟨U,b,e,hm',hg',hv'⟩ := hsrc
  have g : Data μ A b C₀ K q := ⟨h₀,hk,hk',hne,hs,hm',hg',hv',bo,h.cells⟩
  have hd : 0 < normalizer D.τ J := mul_pos (mul_pos D.level.1 (sub_pos.mpr D.level.2))
    (sqrt_pos.mpr (by exact_mod_cast (show 0 < J from hj)))
  exact ⟨fun hr hu' _ ht' => h.rough g e F hB (gn n) hn hd ht' hs' hu' hr (ht L),
    fun hqs _ hx h₁ h₂ => h.smooth g e F hB (gn n) hn hd hD.le hq hqs hx hs' hu h₁ h₂ ht⟩

end
end AHT.Power
