import AHT.Raw.Universal
import Mathlib.Data.Real.Pointwise

/-! Appendix C.1. The reference measure is the unnormalized volume of
the support. Only finiteness, positive mass and bounded coordinates are
used. The integral infimum includes every affine function with intercept. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Pointwise
namespace AHT.Regularization

variable {I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {d n : ℕ} {D : Design I X W Z} {μ : Measure X} {x : X → Fin d → ℝ}

/-- Use the coordinate inclusion for a bounded support and restricted
Lebesgue measure for μ. Boundedness is required only on the support. -/
structure Reference (μ : Measure X) (x : X → Fin d → ℝ) : Prop where
  mass : μ univ ≠ 0
  coord : Measurable x
  bound : ∃ K : ℝ, ∀ᵐ y ∂μ, ∀ j, |x y j| ≤ K

def uniformReference (μ : Measure X) := (μ univ)⁻¹ • μ

theorem Reference.probability [IsFiniteMeasure μ] (h : Reference μ x) :
    IsProbabilityMeasure (uniformReference μ) := by
  refine ⟨?_⟩
  rw [uniformReference, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h.mass (measure_ne_top μ _)]

def affineClass (x : X → Fin d → ℝ) : Set (X → ℝ) :=
  {g | ∃ (a : ℝ) (b : Fin d → ℝ), g = fun y => a + ∑ j, b j * x y j}

omit [MeasurableSpace X] in
theorem affine_zero (x : X → Fin d → ℝ) : 0 ∈ affineClass x :=
  ⟨0, 0, by funext; simp⟩

def affineLoss (μ : Measure X) (x : X → Fin d → ℝ) (f : X → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ g ∈ affineClass x, t = ∫ y, (f y - g y)^2 ∂μ}

def samplePenalty (μ : Measure X) (x : X → Fin d → ℝ)
    (D : Design I X W Z) (z : Fin n → Z) (i : I) : ℝ :=
  (dispersion (D.eval i ∘ D.x ∘ z) + (μ.real univ)⁻¹ * affineLoss μ x (D.eval i)) /
    dispersion (D.Y ∘ z)

variable [IsFiniteMeasure μ] {f : X → ℝ} {B : ℝ}

theorem Reference.integrable
    (h : Reference μ x) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    {g : X → ℝ} (hg : g ∈ affineClass x) :
    Integrable (fun y => (f y - g y)^2) (uniformReference μ) := by
  letI := h.probability
  have h₁ : MemLp f 2 (uniformReference μ) := MemLp.of_bound
    hf.aestronglyMeasurable B (.of_forall fun y => by simpa using hb y)
  obtain ⟨a,b,rfl⟩ := hg
  have hx := h.coord
  obtain ⟨K,hK⟩ := h.bound
  have h₂ : MemLp (fun y => a + ∑ j, b j * x y j) 2 (uniformReference μ) := by
    refine MemLp.of_bound (by fun_prop) (|a| + ∑ j, |b j| * K) ?_
    refine Measure.ae_smul_measure ?_ (μ univ)⁻¹
    filter_upwards [hK] with y hy
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  exact (h₁.sub h₂).integrable_sq

theorem Reference.affine_cost (h : Reference μ x) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ B) :
    sInf (costs (uniformReference μ) (affineClass x) f) =
      (μ.real univ)⁻¹ * affineLoss μ x f := by
  have he : costs (uniformReference μ) (affineClass x) f =
      (μ.real univ)⁻¹ • {t : ℝ | ∃ g ∈ affineClass x, t = ∫ y, (f y - g y)^2 ∂μ} := by
    ext t
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨g,hg,_,rfl⟩
      refine ⟨_, ⟨g,hg,rfl⟩, ?_⟩
      rw [uniformReference,integral_smul_measure,ENNReal.toReal_inv,Measure.real]
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      refine ⟨g,hg,h.integrable hf hb hg,?_⟩
      rw [uniformReference,integral_smul_measure,ENNReal.toReal_inv,Measure.real]
  rw [he, Real.sInf_smul_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  rfl

theorem Reference.penalty_eq (h : Reference μ x) {i : I}
    (hb : ∀ y, |D.eval i y| ≤ B) (z : Fin n → Z) :
    penalty (uniformReference μ) (affineClass x) D z i = samplePenalty μ x D z i := by
  rw [penalty, samplePenalty, h.affine_cost (D.eval_meas i) hb]

/-- The coefficient used in Appendix C. -/
theorem implemented_tuning (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      0 ≤ 9 * Real.sqrt d / n ∧ 9 * Real.sqrt d / n ≤ K/n :=
  ⟨9 * Real.sqrt d, by positivity, .of_forall fun _ => ⟨by positivity, le_rfl⟩⟩

theorem volume_reference {S : Set (Fin d → ℝ)} (hb : Bornology.IsBounded S)
    (hi : (interior S).Nonempty) :
    IsFiniteMeasure (volume.restrict S) ∧ Reference (volume.restrict S) id := by
  obtain ⟨K,hK⟩ := hb.subset_closedBall 0
  refine ⟨isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne,?_,measurable_id,K,
    ae_restrict_of_ae_restrict_of_subset hK
      (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet ?_)⟩
  · rw [Measure.restrict_apply_univ]
    exact ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
  · intro y hy j
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    simpa only [id,Real.norm_eq_abs] using (norm_le_pi_norm y j).trans hy

theorem volume_penalty (S : Set (Fin d → ℝ)) (D : Design I (Fin d → ℝ) W Z)
    (z : Fin n → Z) (i : I) :
    samplePenalty (volume.restrict S) id D z i =
      (dispersion (D.eval i ∘ D.x ∘ z) + (volume.real S)⁻¹ *
        sInf {t : ℝ | ∃ g ∈ affineClass id, t = ∫ y in S, (D.eval i y - g y)^2}) /
        dispersion (D.Y ∘ z) := by
  rw [samplePenalty, Measure.real, Measure.restrict_apply_univ]
  rfl

end AHT.Regularization

open AHT.Regularization AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : System S X W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α C : ℝ} [Nonempty X]
open Size

/-- Proposition C.1 with the displayed intercept, slopes, normalized
integral, empirical variances and any measurable choice of maximizing frame. -/
theorem regularized_affine_any (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {d : ℕ} {μ : Measure X} [IsFiniteMeasure μ] {x : X → Fin d → ℝ} (hx : Reference μ x)
    {r : ℕ → ℝ} (hr : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (0 < dispersion (D.Y ∘ z) → ∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) + r n * samplePenalty μ x D z (fit n i z) ≤
        (U.rule Q fit).objective i z f + r n * samplePenalty μ x D z f)) :
    Guarantees D H law s hm := by
  letI := hx.probability
  apply regularized_selected_fit_any p a h hs ha ha' Q hm
    (ν := uniformReference μ) (L := affineClass x) (r := r)
  refine ⟨affine_zero x,hr,?_,?_⟩
  · exact hf.mono fun _ hn z i hi => (hn z i hi).1
  · obtain ⟨B,_,hb⟩ := h.entropy.envelope
    filter_upwards [hf] with n hn
    intro z i hi hd f hmem
    obtain ⟨hfit,hmin⟩ := hn z i hi
    have he (u : I) (hu : u ∈ restricted S T n i) :=
      hx.penalty_eq (hb u (h.subset _ (index_pos S n i) hu)) z
    change (U.rule Q fit).objective i z (fit n i z) +
        r n * penalty _ _ D z (fit n i z) ≤ _
    rw [he _ hfit, he _ hmem]
    exact hmin hd f hmem

/-- In the Euclidean model the support conditions imply every reference
measure hypothesis of the general result. -/
theorem regularized_volume_any {d : ℕ} {D : Design I (Fin d → ℝ) W Z}
    {U : System S (Fin d → ℝ) W} {g : Grams U D law} (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {Y : Set (Fin d → ℝ)} (hb : Bornology.IsBounded Y) (hi : (interior Y).Nonempty)
    {r : ℕ → ℝ} (hr : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (0 < dispersion (D.Y ∘ z) → ∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) + r n * samplePenalty (volume.restrict Y) id D z (fit n i z) ≤
        (U.rule Q fit).objective i z f + r n * samplePenalty (volume.restrict Y) id D z f)) :
    Guarantees D H law s hm := by
  obtain ⟨hμ,hx⟩ := volume_reference hb hi
  exact regularized_affine_any p a h hs ha ha' Q hx hr hm hf

end AHT.Raw
