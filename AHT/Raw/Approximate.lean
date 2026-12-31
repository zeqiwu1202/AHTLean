import AHT.Main.Approximate
import AHT.Raw.AffinePenalty

/-! Proposition C.1 with an additive optimization error. Only the
fitted values on the selected sample grid enter the rejection event. -/
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace AHT.Regularization

theorem samplePenalty_zero {I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {n d : ℕ} (μ : Measure X) (x : X → Fin d → ℝ)
    (D : Design I X W Z) (z : Fin n → Z) (i : I) (hz : dispersion (D.Y ∘ z) = 0) :
    samplePenalty μ x D z i = 0 := by
  rw [samplePenalty,hz,div_zero]

end AHT.Regularization

namespace AHT.NPQIV.Rule
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : RES.Scan P} {D : Design I X W Z} (A : Rule S D)

/-- Observable fitted values on the selected event. No measurable space
on the abstract index type I and no regularity off the event are needed. -/
def MeasurableSelectedValues : Prop :=
  ∀ n i (k : Fin n), ∃ v : (Fin n → Z) → ℝ, Measurable v ∧
    ∀ z, i ∈ S.slots n (A.singular n z) → v z = D.eval (A.fit n i z) (D.x (z k))

theorem isTest_of_selected_values (hσ : ∀ n i, Measurable fun z => A.singular n z i)
    (hg : A.GramMeasurable) (hf : A.MeasurableSelectedValues) (α : ℝ) : A.IsTest α := by
  classical
  intro n
  rw [rejection,Set.setOf_exists]
  refine MeasurableSet.iUnion fun i => ?_
  choose v hv he using hf n i
  let B (k : Fin n) := {z : Fin n → Z | D.Y (z k) ≤ v k z}
  let e (k : Fin n) (z : Fin n → Z) := (B k).indicator (fun _ => (1 : ℝ)) z - D.τ
  have em (k : Fin n) : Measurable (e k) :=
    (measurable_const.indicator (measurableSet_le
      (D.Y_meas.comp (measurable_pi_apply k)) (hv k))).sub measurable_const
  let w (z : Fin n → Z) (k : Fin n) := e k z • A.instrument n i z (D.w (z k))
  let V (z : Fin n → Z) := Power.quadratic (w z) / (n * Power.normalizer D.τ (S.J n i))
  have hV : Measurable V := by
    simp only [V,Power.quadratic,Power.off_sum,w,real_inner_smul_left,real_inner_smul_right]
    exact (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
      (em l).mul ((em k).mul (hg n i k l))).div measurable_const
  have eq : {z : Fin n → Z | i ∈ S.slots n (A.singular n z) ∧
      S.critical α n i (A.singular n z) < A.statistic i z (A.fit n i z)} =
      {z | i ∈ S.slots n (A.singular n z)} ∩
      {z | S.critical α n i (A.singular n z) < V z} := by
    ext z
    by_cases hi : i ∈ S.slots n (A.singular n z)
    · have hw : w z = A.scores i z (A.fit n i z) := by
        funext k
        simp only [w,scores,e,B,Design.score,Design.below,Set.indicator_apply,
          Set.mem_setOf_eq,he k z hi]
      simp only [Set.mem_inter_iff,Set.mem_setOf_eq,V,hw,statistic]
    · simp [hi]
  rw [eq]
  exact (S.measurable_slot (hσ n) i).inter (measurableSet_lt
    (S.measurable_critical (hσ n) α i) hV)

end AHT.NPQIV.Rule

open AHT.Regularization AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : System S X W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α C ε : ℝ} [Nonempty X]
open Size

theorem approximate_selected_fit_any (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {ν : Measure X} [IsProbabilityMeasure ν] {L : Set (X → ℝ)} {r : ℕ → ℝ}
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : SelectedApproximate (U.rule Q fit) T ν L r ε) : Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := p.provides h Q
  exact NPQIV.approximate_selected_fit (h.sieves Q fit)
    (h.inputs Q ext fit) hs ha ha' hm hf

/-- Proposition C.1 with the displayed intercept, slopes, normalized
integral, empirical variances and any measurable choice of maximizing frame. -/
theorem approximate_affine_any (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {d : ℕ} {μ : Measure X} [IsFiniteMeasure μ] {x : X → Fin d → ℝ} (hx : Reference μ x)
    {r : ℕ → ℝ} (hr : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hε : 0 < ε)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) + r n * samplePenalty μ x D z (fit n i z) ≤
        (U.rule Q fit).objective i z f + r n * samplePenalty μ x D z f + ε/n)) :
    Guarantees D H law s hm := by
  letI := hx.probability
  apply approximate_selected_fit_any p a h hs ha ha' Q hm
    (ν := uniformReference μ) (L := affineClass x) (r := r) (ε := ε)
  refine ⟨affine_zero x,hr,hε,?_⟩
  · obtain ⟨B,_,hb⟩ := h.entropy.envelope
    filter_upwards [hf] with n hn
    intro z i hi
    obtain ⟨hfit,hmin⟩ := hn z i hi
    refine ⟨hfit,?_⟩
    intro f hmem
    have he (u : I) (hu : u ∈ restricted S T n i) :=
      hx.penalty_eq (hb u (h.subset _ (index_pos S n i) hu)) z
    change (U.rule Q fit).objective i z (fit n i z) +
        r n * penalty _ _ D z (fit n i z) ≤ _
    rw [he _ hfit, he _ hmem]
    exact hmin f hmem

/-- In the Euclidean model the support conditions imply every reference
measure hypothesis of the general result. -/
theorem approximate_volume_any {d : ℕ} {D : Design I (Fin d → ℝ) W Z}
    {U : System S (Fin d → ℝ) W} {g : Grams U D law} (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {Y : Set (Fin d → ℝ)} (hb : Bornology.IsBounded Y) (hi : (interior Y).Nonempty)
    {r : ℕ → ℝ} (hr : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hε : 0 < ε)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) + r n * samplePenalty (volume.restrict Y) id D z (fit n i z) ≤
        (U.rule Q fit).objective i z f + r n * samplePenalty (volume.restrict Y) id D z f + ε/n)) :
    Guarantees D H law s hm := by
  obtain ⟨hμ,hx⟩ := volume_reference hb hi
  exact approximate_affine_any p a h hs ha ha' Q hx hr hm hε hf

/-- C.1 from measurable selected fitted values and one positive error constant. -/
theorem approximate_volume_measurable {d : ℕ} {D : Design I (Fin d → ℝ) W Z}
    {U : System S (Fin d → ℝ) W} {g : Grams U D law} (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {Y : Set (Fin d → ℝ)} (hb : Bornology.IsBounded Y) (hi : (interior Y).Nonempty)
    {r : ℕ → ℝ} (hr : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I}
    (hm : (U.rule Q fit).MeasurableSelectedValues)
    (hε : 0 < ε)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) + r n * samplePenalty (volume.restrict Y) id D z (fit n i z) ≤
        (U.rule Q fit).objective i z f + r n * samplePenalty (volume.restrict Y) id D z f + ε/n)) :
    ∃ ht : (U.rule Q fit).IsTest α, Guarantees D H law s ht := by
  have ht := (U.rule Q fit).isTest_of_selected_values
    (System.measurable_singular Q fit) (System.measurable_gram Q fit) hm α
  exact ⟨ht,approximate_volume_any p a h hs ha ha' Q hb hi hr ht hε hf⟩

/-- The coefficient in Appendix C, conditional on the achieved gap. -/
theorem approximate_implemented {d : ℕ} {D : Design I (Fin d → ℝ) W Z}
    {U : System S (Fin d → ℝ) W} {g : Grams U D law} (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {Y : Set (Fin d → ℝ)} (hb : Bornology.IsBounded Y) (hi : (interior Y).Nonempty)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I}
    (hm : (U.rule Q fit).MeasurableSelectedValues)
    (hε : 0 < ε)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) +
        (9 * Real.sqrt d / n) * samplePenalty (volume.restrict Y) id D z (fit n i z) ≤
        (U.rule Q fit).objective i z f +
        (9 * Real.sqrt d / n) * samplePenalty (volume.restrict Y) id D z f + ε/n)) :
    ∃ ht : (U.rule Q fit).IsTest α, Guarantees D H law s ht := by
  exact approximate_volume_measurable p a h hs ha ha' Q hb hi
    (r := fun n => 9 * Real.sqrt d / n) (implemented_tuning d) hm hε hf

/-- Proposition C.1 for any reference measure of finite positive mass.
The normalized squared error is minimized over affine functions with
integrable squared error. The zero function is always available. -/
theorem finite_volume_selected {d : ℕ} {D : Design I (Fin d → ℝ) W Z}
    {U : System S (Fin d → ℝ) W} {g : Grams U D law} (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {μ : Measure (Fin d → ℝ)} (hvol : 0 < μ Set.univ) (hfin : μ Set.univ < ⊤)
    {r : ℕ → ℝ} (hr : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I}
    (hm : (U.rule Q fit).MeasurableSelectedValues)
    (hε : 0 < ε)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) +
        r n * penalty (uniformReference μ) (affineClass id) D z (fit n i z) ≤
        (U.rule Q fit).objective i z f +
        r n * penalty (uniformReference μ) (affineClass id) D z f + ε/n)) :
    ∃ ht : (U.rule Q fit).IsTest α, Guarantees D H law s ht := by
  have ht := (U.rule Q fit).isTest_of_selected_values
    (System.measurable_singular Q fit) (System.measurable_gram Q fit) hm α
  letI : IsProbabilityMeasure (uniformReference μ) := by
    constructor
    rw [uniformReference, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hvol.ne' hfin.ne]
  exact ⟨ht,approximate_selected_fit_any p a h hs ha ha' Q ht
    (ν := uniformReference μ) (L := affineClass id) (r := r)
    (ε := ε) ⟨affine_zero id, hr, hε, hf⟩⟩

end AHT.Raw

alias AHT.ACReview.finite_volume_selected := AHT.Raw.finite_volume_selected
