import AHT.Raw.Approximate
import AHT.Raw.MixedVolume

/-! The regularized criterion in Appendix C. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
namespace AHT.Regularization

variable {d n : ℕ} {I W Z : Type} [MeasurableSpace W] [MeasurableSpace Z]

/-- The infimum is taken over all intercepts and slopes, including those
with infinite squared error. Only the infimum is converted to a real number. -/
def affineError (μ : Measure (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ ℓ ∈ affineClass (id : (Fin d → ℝ) → _), ∫⁻ x, ENNReal.ofReal ((f x - ℓ x)^2) ∂μ

variable {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} {B : ℝ}

theorem zero_error_integrable [IsFiniteMeasure μ] (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x => (f x - (0 : (Fin d → ℝ) → ℝ) x)^2) μ := by
  simp only [Pi.zero_apply, sub_zero]
  exact (integrable_const (B^2)).mono' (by fun_prop) (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hb x).trans (le_abs_self _)))

/-- The zero function gives a finite comparison even on an unbounded support. -/
theorem affineError_lt_top [IsFiniteMeasure μ] (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    affineError μ f < ∞ := by
  have hi := zero_error_integrable (μ := μ) hf hb
  unfold affineError
  exact lt_of_le_of_lt (iInf₂_le 0 (affine_zero id))
    ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mp hi.2)

/-- Finite squared errors give the same infimum in the real-valued criterion. -/
theorem affineError_eq [IsFiniteMeasure μ] (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    (affineError μ f).toReal = sInf (costs μ (affineClass id) f) := by
  have hn (ℓ : (Fin d → ℝ) → ℝ) :
      0 ≤ᶠ[ae μ] fun x => (f x - ℓ x)^2 := .of_forall fun _ => sq_nonneg _
  have hi (ℓ : (Fin d → ℝ) → ℝ) (hℓ : ℓ ∈ affineClass id)
      (h : (∫⁻ x, ENNReal.ofReal ((f x - ℓ x)^2) ∂μ) < ∞) :
      Integrable (fun x => (f x - ℓ x)^2) μ := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal (hn ℓ)).mpr h⟩
    obtain ⟨a,b,rfl⟩ := hℓ
    simp only [id]
    fun_prop
  have ht := affineError_lt_top (μ := μ) hf hb
  have ne : (costs μ (affineClass id) f).Nonempty := by
    exact ⟨_, 0, affine_zero id, zero_error_integrable hf hb, rfl⟩
  refine le_antisymm (le_csInf ne ?_) ((ENNReal.ofReal_le_iff_le_toReal ht.ne).mp ?_)
  · rintro _ ⟨ℓ,hℓ,h,rfl⟩
    rw [integral_eq_lintegral_of_nonneg_ae (hn ℓ) h.1]
    exact ENNReal.toReal_mono ((hasFiniteIntegral_iff_ofReal (hn ℓ)).mp h.2).ne
      (iInf₂_le ℓ hℓ)
  · refine le_iInf₂ fun ℓ hℓ => ?_
    by_cases h : (∫⁻ x, ENNReal.ofReal ((f x - ℓ x)^2) ∂μ) = ∞
    · rw [h]; exact le_top
    have h' := hi ℓ hℓ (lt_top_iff_ne_top.mpr h)
    apply (ENNReal.ofReal_le_iff_le_toReal h).mpr
    rw [← integral_eq_lintegral_of_nonneg_ae (hn ℓ) h'.1]
    exact csInf_le ⟨0, costs_nonneg _ _ _⟩ ⟨ℓ,hℓ,h',rfl⟩

/-- Moving the normalizing constant outside the infimum gives the factor in (C.1). -/
theorem normalized_affineError (hp : 0 < μ univ) (hfin : μ univ < ∞)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    sInf (costs (uniformReference μ) (affineClass id) f) =
      (μ.real univ)⁻¹ * (affineError μ f).toReal := by
  letI : IsFiniteMeasure μ := ⟨hfin⟩
  have he : costs (uniformReference μ) (affineClass id) f =
      (μ.real univ)⁻¹ • costs μ (affineClass id) f := by
    ext t
    rw [Set.mem_smul_set]
    have hi {g : (Fin d → ℝ) → ℝ} : Integrable g (uniformReference μ) ↔ Integrable g μ :=
      integrable_smul_measure (ENNReal.inv_ne_zero.mpr hfin.ne) (ENNReal.inv_ne_top.mpr hp.ne')
    constructor
    · rintro ⟨ℓ,hℓ,h,rfl⟩
      refine ⟨_, ⟨ℓ,hℓ,hi.mp h,rfl⟩, ?_⟩
      rw [uniformReference,integral_smul_measure,ENNReal.toReal_inv,Measure.real]
    · rintro ⟨_,⟨ℓ,hℓ,h,rfl⟩,rfl⟩
      refine ⟨ℓ,hℓ,hi.mpr h,?_⟩
      rw [uniformReference,integral_smul_measure,ENNReal.toReal_inv,Measure.real]
  rw [he,Real.sInf_smul_of_nonneg (inv_nonneg.mpr measureReal_nonneg),affineError_eq hf hb]
  rfl

/-- The penalty in (C.1), with the convention for a constant sample response. -/
def mixedPenalty (discrete : Finset (Fin d)) (X : Set (Fin d → ℝ))
    (D : Design I (Fin d → ℝ) W Z) (z : Fin n → Z) (i : I) : ℝ :=
  if dispersion (D.Y ∘ z) = 0 then 0 else
    (dispersion (D.eval i ∘ D.x ∘ z) +
      ((mixedVolume discrete).real X)⁻¹ *
        (affineError ((mixedVolume discrete).restrict X) (D.eval i)).toReal) /
      dispersion (D.Y ∘ z)

theorem mixedPenalty_zero (discrete : Finset (Fin d)) (X : Set (Fin d → ℝ))
    (D : Design I (Fin d → ℝ) W Z) (z : Fin n → Z) (i : I)
    (hz : dispersion (D.Y ∘ z) = 0) : mixedPenalty discrete X D z i = 0 := by
  rw [mixedPenalty, if_pos hz]

theorem mixedPenalty_eq {discrete : Finset (Fin d)} {X : Set (Fin d → ℝ)}
    (hp : 0 < mixedVolume discrete X) (hfin : mixedVolume discrete X < ∞)
    {D : Design I (Fin d → ℝ) W Z} {i : I} (hb : ∀ x, |D.eval i x| ≤ B) (z : Fin n → Z) :
    penalty (uniformReference ((mixedVolume discrete).restrict X)) (affineClass id) D z i =
      mixedPenalty discrete X D z i := by
  by_cases hz : dispersion (D.Y ∘ z) = 0
  · rw [mixedPenalty_zero _ _ _ _ _ hz, penalty, hz, div_zero]
  rw [mixedPenalty, if_neg hz, penalty,
    normalized_affineError (by rwa [Measure.restrict_apply_univ])
      (by rwa [Measure.restrict_apply_univ]) (D.eval_meas i) hb,
    Measure.real, Measure.restrict_apply_univ]
  rfl

end AHT.Regularization

open AHT.Regularization AHT.RES AHT.NPQIV
namespace AHT.Raw
open Size
variable {P I W Z : Type} [MeasurableSpace W] [MeasurableSpace Z]
  {d : ℕ} {S : Scan P} {D : Design I (Fin d → ℝ) W Z} {law : P → ProbabilityMeasure Z}
  {U : System S (Fin d → ℝ) W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α A C : ℝ} {discrete : Finset (Fin d)} {X : Set (Fin d → ℝ)}

/-- Proposition C.1. A single tolerance C/n applies to all selected pairs
and all competitors in the restricted sieve. -/
theorem mixed_volume_selected (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T A)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    (hvol : 0 < mixedVolume discrete X) (hfin : mixedVolume discrete X < ∞)
    {lam : ℕ → ℝ} (hlam : ∀ n > 0, 0 ≤ lam n)
    (hrate : lam =O[atTop] (fun n : ℕ => (1 : ℝ) / n))
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I}
    (hm : (U.rule Q fit).MeasurableSelectedValues) (hC : 0 < C)
    (hf : ∀ n > 0, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ φ ∈ restricted S T n i,
        (U.rule Q fit).objective i z (fit n i z) +
          lam n * mixedPenalty discrete X D z (fit n i z) ≤
        (U.rule Q fit).objective i z φ +
          lam n * mixedPenalty discrete X D z φ + C/n)) :
    ∃ ht : (U.rule Q fit).IsTest α, Guarantees D H law s ht := by
  apply finite_volume_selected p a h hs ha ha' Q
    (μ := (mixedVolume discrete).restrict X)
    (by rwa [Measure.restrict_apply_univ]) (by rwa [Measure.restrict_apply_univ])
    (r := lam) _ hm hC
  · obtain ⟨B,_,hb⟩ := h.entropy.envelope
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro z i hi
    obtain ⟨hfit,hmin⟩ := hf n hn z i hi
    refine ⟨hfit, fun φ hφ => ?_⟩
    have he (u : I) (hu : u ∈ restricted S T n i) :=
      mixedPenalty_eq hvol hfin (D := D) (i := u) (hb u (h.subset _ (index_pos S n i) hu)) z
    rw [he _ hfit,he _ hφ]
    exact hmin φ hφ
  · obtain ⟨K,hK,hb⟩ := hrate.exists_pos
    refine ⟨K,hK.le,?_⟩
    filter_upwards [eventually_gt_atTop 0, hb.bound] with n hn hbound
    rw [Real.norm_of_nonneg (hlam n hn),Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc,mul_one] at hbound
    exact ⟨hlam n hn,hbound⟩

/-- The choice of penalty weight used in Appendix C. -/
theorem mixed_volume_implemented (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T A)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    (hvol : 0 < mixedVolume discrete X) (hfin : mixedVolume discrete X < ∞)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I}
    (hm : (U.rule Q fit).MeasurableSelectedValues) (hC : 0 < C)
    (hf : ∀ n > 0, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ φ ∈ restricted S T n i,
        (U.rule Q fit).objective i z (fit n i z) +
          (9 * Real.sqrt d / n) * mixedPenalty discrete X D z (fit n i z) ≤
        (U.rule Q fit).objective i z φ +
          (9 * Real.sqrt d / n) * mixedPenalty discrete X D z φ + C/n)) :
    ∃ ht : (U.rule Q fit).IsTest α, Guarantees D H law s ht := by
  refine mixed_volume_selected p a h hs ha ha' Q hvol hfin
    (lam := fun n => 9 * Real.sqrt d / n) (fun _ _ => by positivity) ?_ hm hC hf
  refine Asymptotics.isBigO_iff.mpr ⟨9 * Real.sqrt d, .of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc,mul_one]

end AHT.Raw
