import AHT.Raw.MixedPenalty

/-! The variance component of the penalty for the IPDL restricted fit. -/
noncomputable section
open MeasureTheory Filter Set
open AHT.Regularization AHT.RES AHT.NPQIV AHT.Raw AHT.Size
namespace AHT.Applications.Design.Cereal

variable {I W Z : Type} [MeasurableSpace W] [MeasurableSpace Z] {n d : ℕ}

def variancePenalty (D : AHT.Design I (Fin d → ℝ) W Z) (z : Fin n → Z) (u : I) :=
  dispersion (D.eval u ∘ D.x ∘ z) / dispersion (D.Y ∘ z)

theorem variance_bounds (D : AHT.Design I (Fin d → ℝ) W Z) (z : Fin n → Z) (u : I)
    (discrete : Finset (Fin d)) (X : Set (Fin d → ℝ)) :
    0 ≤ variancePenalty D z u ∧ variancePenalty D z u ≤ mixedPenalty discrete X D z u := by
  unfold variancePenalty mixedPenalty
  split
  · rename_i hz
    simp [hz]
  · exact ⟨div_nonneg (dispersion_nonneg _) (dispersion_nonneg _),
      div_le_div_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.mpr measureReal_nonneg) ENNReal.toReal_nonneg))
        (dispersion_nonneg _)⟩

/-- Allowing all functions as approximants sets the approximation term
in the general penalty bound to zero for every candidate. -/
theorem variance_eq (D : AHT.Design I (Fin d → ℝ) W Z) (z : Fin n → Z) (u : I)
    (ν : Measure (Fin d → ℝ)) : penalty ν univ D z u = variancePenalty D z u := by
  have he : sInf (costs ν univ (D.eval u)) = 0 := by
    apply IsLeast.csInf_eq
    exact ⟨⟨D.eval u,mem_univ _,by simp,by simp⟩,costs_nonneg ν univ (D.eval u)⟩
  rw [penalty,he,add_zero,variancePenalty]

variable {P : Type} {S : Scan P} {D : AHT.Design I (Fin d → ℝ) W Z}
  {law : P → ProbabilityMeasure Z} {U : System S (Fin d → ℝ) W}
  {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α A C : ℝ}

/-- Proposition C.1 for the variance-only criterion in Appendix F. -/
theorem variance_selected (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T A)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {lam : ℕ → ℝ} (hlam : ∀ n > 0, 0 ≤ lam n)
    (hrate : lam =O[atTop] (fun n : ℕ => (1 : ℝ) / n))
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I}
    (hm : (U.rule Q fit).MeasurableSelectedValues) (hC : 0 < C)
    (hf : ∀ n > 0, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ φ ∈ restricted S T n i,
        (U.rule Q fit).objective i z (fit n i z) +
          lam n * variancePenalty D z (fit n i z) ≤
        (U.rule Q fit).objective i z φ + lam n * variancePenalty D z φ + C/n)) :
    ∃ ht : (U.rule Q fit).IsTest α, Guarantees D H law s ht := by
  have ht := (U.rule Q fit).isTest_of_selected_values
    (System.measurable_singular Q fit) (System.measurable_gram Q fit) hm α
  refine ⟨ht,approximate_selected_fit_any p a h hs ha ha' Q ht
    (ν := Measure.dirac 0) (L := univ) (r := lam) (ε := C) ⟨mem_univ _,?_,hC,?_⟩⟩
  · obtain ⟨K,hK,hb⟩ := hrate.exists_pos
    refine ⟨K,hK.le,?_⟩
    filter_upwards [eventually_gt_atTop 0, hb.bound] with n hn hbound
    rw [Real.norm_of_nonneg (hlam n hn),Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc,mul_one] at hbound
    exact ⟨hlam n hn,hbound⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    intro z i hi
    obtain ⟨hfit,hmin⟩ := hf n hn z i hi
    refine ⟨hfit, fun φ hφ => ?_⟩
    rw [variance_eq,variance_eq]
    exact hmin φ hφ

end AHT.Applications.Design.Cereal
