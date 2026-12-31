import AHT.External.Process
import AHT.External.Entropy

/-! From the one-sided bracketing lemma to Han's entropy integral. -/
open MeasureTheory Set Real
noncomputable section
namespace AHT.Empirical
universe u v

/-- Han (2021), Remark 2.2, (2.6), σ = 1, evaluated at an admissible
positive γ with an integrable upper bound u on the entropy integrand.
We require u ≥ 1 to avoid a degenerate entropy bound for singletons.
doi:10.1214/21-AOS2049 -/
def HanTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (I : Type v) [Countable I] [Nonempty I] (f : I → Ω → ℝ),
      (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ 1) →
      ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1/2) → ∀ u : ℝ → ℝ,
        IntegrableOn u (Ioc γ 1) volume → (∀ ε ∈ Ioc γ 1, 1 ≤ u ε) →
        (∀ ε ∈ Ioc γ 1, bracketBound μ f 2 ε ((u ε)^2)) →
        ∀ n : ℕ, 0 < n → expectedProcess μ f n ≤
          C * (√(n:ℝ)*γ + ∫ ε in Ioc γ 1, u ε)

theorem han_two (vdw : VanDerVaartWellner.{u,v}) : HanTwo.{u,v} := by
  obtain ⟨K,hK,h⟩ := vdw
  refine ⟨28*K+16,by positivity,?_⟩
  intro Ω _ μ _ I _ _ f hm hb γ hγ u hu hl he n hn
  let J := ∫ ε in Ioc γ 1, u ε
  have hJ : 1/2 ≤ J := integral_floor hγ.2 hu hl
  have hγ₀ := hγ.1
  have side (g : I → Ω → ℝ) (hgm : ∀ i, Measurable (g i)) (hgb : ∀ i z, |g i z| ≤ 1)
      (hge : ∀ ε ∈ Ioc γ 1, bracketBound μ g 2 ε ((u ε)^2)) :
      ∃ Z : (Fin n → Ω) → ℝ, Integrable Z (iid μ n) ∧ (∀ x, 0 ≤ Z x) ∧
        (∀ x i, process μ (g i) x ≤ Z x + 8*γ*√(n:ℝ)) ∧ (∫ x, Z x ∂iid μ n) ≤ 14*K*J := by
    obtain ⟨hf,hi,hb'⟩ := entropy_two hγ hu hl hge
    obtain ⟨e,he',hp⟩ := h Ω μ I g hgm hgb 2 γ hγ₀.le (by linarith [hγ.2])
      (class_diameter hgb) hf hi n hn
    obtain ⟨hz,hz₀,hz'⟩ := positive_control μ hgm hgb (by positivity) he' n
    obtain ⟨i⟩ := ‹Nonempty I›
    have ha := scalar_process μ (hgm i) (fun z => (hgb i z).trans (by norm_num)) hn
    have hom : Measurable (oscillation g i) :=
      Measurable.iSup fun j => by simpa only [Real.norm_eq_abs] using ((hgm j).sub (hgm i)).norm
    have hob (z) : |oscillation g i z| ≤ 2 := by
      rw [abs_of_nonneg (show 0 ≤ oscillation g i z from Real.iSup_nonneg fun _ => abs_nonneg _)]
      exact ciSup_le fun j => class_diameter hgb j i z
    have ho := scalar_process μ hom hob hn
    refine ⟨_,hz,hz₀,hz',(hp i).trans ?_⟩
    rw [show 14*K*J = K*(14*J) by ring]
    apply mul_le_mul_of_nonneg_left _ hK.le
    change _ ≤ 6 * J at hb'
    linarith
  obtain ⟨X,hX,hX₀,hX',hXJ⟩ := side f hm hb he
  obtain ⟨Y,hY,hY₀,hY',hYJ⟩ := side (fun i z => -f i z) (fun i => (hm i).neg)
    (fun i z => by simpa using hb i z) (fun ε hε => (he ε hε).negClass)
  have hs : 0 < √(n:ℝ) := by positivity
  have hxy (x : Fin n → Ω) : supSum (center μ f) n x / √(n:ℝ) ≤
      X x + Y x + 16*γ*√(n:ℝ) := by
    apply (div_le_iff₀ hs).mpr
    refine ciSup_le fun i => ?_
    have hneg : process μ (fun z => -f i z) x = -process μ (f i) x := by
      simp only [process,integral_neg,neg_sub_neg,← Finset.sum_neg_distrib,← neg_div]
      simp [Finset.sum_sub_distrib]
    have hm' := hY' x i
    rw [hneg] at hm'
    rw [← div_le_iff₀ hs,← abs_of_pos hs,← abs_div,abs_le,abs_of_pos hs]
    change -_ ≤ process μ (f i) x ∧ process μ (f i) x ≤ _
    constructor <;> linarith [hX₀ x,hY₀ x,hX' x i,show 0 ≤ γ*√(n:ℝ) by positivity]
  rw [expectedProcess,← integral_div]
  have hc := integrable_const (μ := iid μ n) (16*γ*√(n:ℝ))
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    div_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _) hs.le)
    ((hX.add hY).add hc) (.of_forall hxy)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (show Integrable (fun x => X x + Y x) _ from hX.add hY) hc,integral_add hX hY,integral_const,
    probReal_univ,one_smul]
  change _ ≤ (28*K+16) * (√(n:ℝ)*γ + J)
  nlinarith [show 0 ≤ K * (√(n:ℝ)*γ) by positivity]

end AHT.Empirical
