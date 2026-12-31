import AHT.Main.ConditionalMoment

/-! Proposition C.1. For the size proof, use the deterministic comparator
of Lemma B.11 at omitted dimensions. The observed test uses only the
selected fits, and the power argument needs only their feasibility. -/
noncomputable section
open MeasureTheory Filter

namespace AHT.Size.NullData

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {μ : P → Measure Z}
  [∀ p, IsProbabilityMeasure (μ p)] {G : RES.Family S μ} (U : NullData D G)

/-- The fallback may depend on the null law. It is used only in the proof. -/
def extend (g : ℕ → P → I) : NullData D G :=
  { U with fit := fun n p i z =>
      if i ∈ S.slots n (G.observed n p z) then U.fit n p i z else g n p }

theorem extend_rejection (g : ℕ → P → I) (α : ℝ) (n : ℕ) (p : P) :
    (U.extend g).rejection α n p = U.rejection α n p := by
  ext z
  have eq (i : ℕ) (hi : i ∈ S.slots n (G.observed n p z)) :
      (U.extend g).feasible n p i z = U.feasible n p i z := by
    simp only [feasible, extend, if_pos hi]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,(eq i hi) ▸ h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,(eq i hi).symm ▸ h⟩

end AHT.Size.NullData

namespace AHT.NPQIV
open Regularization

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {A : Rule S D} {T : ℕ → Set I} {ν : Measure X} {L : Set (X → ℝ)} {r : ℕ → ℝ}
  {H : Classes I} {s : Smoothness} {α a : ℝ}

/-- Feasibility and the comparison with every competitor, including
samples of zero variance. The same tolerance a is used for every index. -/
def NearFit (A : Rule S D) (T : ℕ → Set I) (ν : Measure X) (L : Set (X → ℝ))
    (r : ℕ → ℝ) (a : ℝ) (n i : ℕ) (z : Fin n → Z) (u : I) : Prop :=
  u ∈ restricted S T n i ∧ ∀ f ∈ restricted S T n i,
    A.objective i z u + r n * penalty ν L D z u ≤
      A.objective i z f + r n * penalty ν L D z f + a/n

structure SelectedApproximate (A : Rule S D) (T : ℕ → Set I) (ν : Measure X)
    (L : Set (X → ℝ)) (r : ℕ → ℝ) (a : ℝ) : Prop where
  zero : 0 ∈ L
  tuning : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ K/n
  positive : 0 < a
  minimize : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n (A.singular n z),
    NearFit A T ν L r a n i z (A.fit n i z)

variable {G : RES.Family S (fun p => (law p : Measure Z))}
  {R : Coordinates A G} {b C : ℝ}

namespace SelectedApproximate
open Size

/-- On the selected grid, drop the nonnegative penalty of the fit.
Elsewhere the fitted and comparator objectives agree. -/
theorem near_comparison (fit : SelectedApproximate A T ν L r a) :
    ∀ᶠ n in atTop, ∀ i z, ∀ f ∈ restricted S T n i,
      let u := if i ∈ S.slots n (A.singular n z) then A.fit n i z else f
      u ∈ restricted S T n i ∧
      A.objective i z u ≤ A.objective i z f + r n * penalty ν L D z f + a/n := by
  obtain ⟨_,_,ht⟩ := fit.tuning
  filter_upwards [fit.minimize,ht] with n hm hr
  intro i z f hf
  dsimp only
  split
  · rename_i hi
    exact ⟨(hm z i hi).1, (le_add_of_nonneg_right (mul_nonneg hr.1 (penalty_nonneg ..))).trans
      ((hm z i hi).2 f hf)⟩
  · exact ⟨hf, (le_add_of_nonneg_right (mul_nonneg hr.1 (penalty_nonneg ..))).trans
      (le_add_of_nonneg_right (div_nonneg fit.positive.le (Nat.cast_nonneg _)))⟩

/-- The same h_n works at each index of the upper grid. The resulting
objective allowance is uniform in the index and the null law. -/
theorem comparator_bound [IsProbabilityMeasure ν] (fit : SelectedApproximate A T ν L r a)
    (h : Sieves R H T s) (hs : Comparator.Sieves D (underNull D H law) T C) :
    let V := (withVariance (R.nullData H) h.B).extend
      (Comparator.select (S.reindex (fun p : null D H law => p.val)) hs)
    (∀ᶠ n in atTop, ∀ p : null D H law, ∀ i ≤ S.plus n p.val, ∀ z, V.fit n p i z ∈ restricted S T n i) ∧
    ∃ K, (V.replace hs).Approximation K := by
  let S₀ := S.reindex (fun p : null D H law => p.val)
  let g := Comparator.select S₀ hs
  let V := (withVariance (R.nullData H) h.B).extend g
  have hc : ∀ᶠ n in atTop, ∀ p i z, V.fit n p i z ∈ restricted S T n i ∧
      V.objective n p i z (V.fit n p i z) ≤
        V.objective n p i z (g n p) + r n * penalty ν L D z (g n p) + a/n := by
    filter_upwards [fit.near_comparison] with n hn
    intro p i z
    have hx := hn i z (g n p) (Comparator.member S₀ hs n p i)
    dsimp only at hx
    rw [R.singular n p.val, ← R.objective_eq H n i p, ← R.objective_eq H n i p] at hx
    exact hx
  obtain ⟨A₀,hA,ht⟩ := fit.tuning
  obtain ⟨B,_,hb⟩ := h.entropy.envelope
  have hpos := hs.nonneg
  have hdim := Comparator.positive S₀
  refine ⟨hc.mono (fun _ hn p i _ z => (hn p i z).1), _,
    (V.replace hs).relaxed (C := Comparator.scale S₀ C) (L := A₀ * cap h.B B + a)
      (by unfold Comparator.scale; positivity)
      (add_nonneg (mul_nonneg hA (cap_nonneg _ _)) fit.positive.le) ?_
      (variance_uniform (R.nullData H) (fun p => h.F p.val) h.hB) ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Comparator.bound S₀ hs hn
  · filter_upwards [ht,hc,eventually_gt_atTop 0] with n hr hn hn'
    intro p i _ z hz
    have hv : (width h.B)^2/24 ≤ dispersion (D.Y ∘ z) := not_not.mp hz
    have hm := h.subset _ (index_pos S n i) (Comparator.member S₀ hs n p i)
    have hp := penalty_bound ν L fit.zero (hb (g n p) hm) h.hB hn' hv
    have hu : r n * penalty ν L D z (g n p) ≤ A₀ * cap h.B B / n :=
      (mul_le_mul hr.2 hp (penalty_nonneg ..) (by positivity)).trans_eq (by ring)
    rw [add_div, ← add_assoc]
    exact (hn p i z).2.trans (add_le_add_left (add_le_add_right hu _) _)

theorem comparator_size [IsProbabilityMeasure ν] (fit : SelectedApproximate A T ν L r a)
    (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Comparator.Sieves D (underNull D H law) T C) (ha : 0 < α) (hm : A.IsTest α) :
    limsup (fun n => (Power.experiment D H law).size (A.test hm n)) atTop ≤ α := by
  by_cases he : (null D H law).Nonempty
  · haveI : Nonempty (null D H law) := he.to_subtype
    let g := Comparator.select (S.reindex (fun p : null D H law => p.val)) hs
    let V := (withVariance (R.nullData H) h.B).extend g
    have eq (n : ℕ) (p : null D H law) :
        (V.replace hs).rejection α n p = (R.nullData H).rejection α n p :=
      (withVariance (R.nullData H) h.B).extend_rejection g α n p
    obtain ⟨hf,_,hc⟩ := fit.comparator_bound h hs
    simp_rw [R.size_eq H hm, ← eq]
    exact (V.replace hs).size hc ext.power.tropp
      (V.regularity_of_feasible hs hf (h.smooth ext)) ext.tails
      (fun m _ p => V.dobler ext.dobler m p) ha
      (fun n p => by rw [eq]; exact R.rejection_meas H hm n p)
  · have he' : (Power.experiment D H law).null = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    simpa [Problem.size,he'] using ha.le

end SelectedApproximate

theorem approximate_selected_fit [Nonempty X] (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α) [IsProbabilityMeasure ν]
    (fit : SelectedApproximate A T ν L r a) :
    Guarantees D H law s hm := by
  let M := Power.experiment D H law
  have hsize := fit.comparator_size h ext hs ha hm
  obtain ⟨m,hpos,hmiss⟩ := h.miss_selected ext.power ext.tails ha ha' hm
    (fit.minimize.mono fun _ hn z i hi => (hn z i hi).1)
  exact ⟨A.binary hm,s.tends_zero,hsize,m,hpos,M.power_tendsto _ _ hmiss,
    M.risk_limsup _ _ hsize hmiss⟩

end AHT.NPQIV
