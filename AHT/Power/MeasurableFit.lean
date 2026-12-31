import AHT.UpperBound.ScalarTail
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Existence of a measurable restricted fit

The threshold score has two possible values, at distance one. On each
finite sample, each pattern realized by the sieve is realized by one
member of a fixed countable list. The least index attaining the minimum
of the empirical criterion gives a measurable selection. No topology on
the parameter space, compactness of the sieve or uniqueness is needed.
-/

namespace AHT.Power
noncomputable section
open MeasureTheory Filter

variable {I X W Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableSpace Ω] {n : ℕ}

/-- A countably valued exact minimizer, with a measurable index. -/
structure RestrictedFit (T : Set I) (Q : Ω → I → ℝ) where
  candidate : ℕ → T
  index : Ω → ℕ
  measurable_index : Measurable index
  minimum : ∀ z, ∀ h ∈ T, Q z (candidate (index z)) ≤ Q z h

namespace RestrictedFit
variable {T : Set I} {Q : Ω → I → ℝ} (F : RestrictedFit T Q)

def fit (z : Ω) : T := F.candidate (F.index z)

theorem mem (z : Ω) : (F.fit z).val ∈ T := (F.fit z).property

theorem optimal (z : Ω) (h : I) (hh : h ∈ T) : Q z (F.fit z) ≤ Q z h :=
  F.minimum z h hh

theorem measurable [MeasurableSpace I] : Measurable F.fit :=
  (measurable_of_countable F.candidate).comp F.measurable_index

theorem countable : (Set.range F.fit).Countable := by
  refine (Set.countable_range F.candidate).mono ?_
  rintro _ ⟨x,hx⟩
  exact ⟨F.index x,hx⟩

/-- In particular the statistic evaluated at the fit is measurable even
when the sieve is equipped with no measurable structure. -/
theorem statistic {Y : Type*} [MeasurableSpace Y] {U : Ω → T → Y}
    (hm : ∀ f, Measurable fun z => U z f) : Measurable fun z => U z (F.fit z) := by
  have h : Measurable fun z : Ω × ℕ => U z.1 (F.candidate z.2) :=
    measurable_from_prod_countable_left fun k => hm (F.candidate k)
  exact h.comp (measurable_id.prodMk F.measurable_index)

theorem value (hm : ∀ h ∈ T, Measurable fun z => Q z h) :
    Measurable fun z => Q z (F.fit z) :=
  F.statistic (U := fun z h => Q z h) fun h => hm h h.property

/-- Select the first minimizer in a fixed list. -/
private theorem of_list (f : ℕ → T)
    (hm : ∀ k, Measurable fun z => Q z (f k))
    (hfin : ∀ z, (Set.range fun k => Q z (f k)).Finite)
    (hcover : ∀ z, ∀ h ∈ T, ∃ k, Q z (f k) = Q z h) :
    Nonempty (RestrictedFit T Q) := by
  classical
  let best (z : Ω) (k : ℕ) := ∀ l, Q z (f k) ≤ Q z (f l)
  have hex (z : Ω) : ∃ k, best z k := by
    obtain ⟨_,⟨k,rfl⟩,hle⟩ := Set.exists_min_image _ id (hfin z) (Set.range_nonempty _)
    exact ⟨k,fun l => hle _ (Set.mem_range_self l)⟩
  have hbest (k : ℕ) : MeasurableSet {z | best z k} := by
    simp only [best,Set.setOf_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le (hm k) (hm l)
  refine ⟨⟨f,_,measurable_find hex hbest,?_⟩⟩
  intro z h hh
  obtain ⟨k,hk⟩ := hcover z h hh
  exact (Nat.find_spec (hex z) k).trans_eq hk

end RestrictedFit

variable (D : Design I X W Z) {T : Set I}

/-- The uncentered binary vector of the sample. -/
def pattern (z : Fin n → Z) (h : I) (i : Fin n) : Bool := by
  classical
  exact if z i ∈ D.below h then true else false

theorem pattern_meas (h : I) : Measurable fun z : Fin n → Z => pattern D z h := by
  classical
  refine measurable_pi_lambda _ fun i => ?_
  exact Measurable.ite ((measurable_pi_apply i) (D.below_meas h))
    measurable_const measurable_const

theorem score_pattern (z : Fin n → Z) (h : I) (i : Fin n) :
    D.score h (z i) = (if pattern D z h i then 1 else 0) - D.τ := by
  by_cases hh : z i ∈ D.below h <;> simp [Design.score,pattern,hh]

theorem countable_patterns (hne : T.Nonempty) (hs : PointwiseMeasurable (D.score '' T)) :
    ∃ f : ℕ → T, ∀ (n : ℕ) (z : Fin n → Z), ∀ h ∈ T,
      ∃ k, pattern D z (f k) = pattern D z h := by
  obtain ⟨f,hf,hd⟩ := Empirical.countable_scores D hne hs
  refine ⟨fun i => ⟨f i,hf i⟩,?_⟩
  intro m z h hh
  obtain ⟨k,hk⟩ := hd h hh
  have he : ∀ᶠ j in atTop, ∀ i, pattern D z (f (k j)) i = pattern D z h i := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hk (z i)) 1 zero_lt_one] with j hj
    rw [score_pattern D z (f (k j)) i,score_pattern D z h i,Real.dist_eq,
      sub_sub_sub_cancel_right] at hj
    cases ha : pattern D z (f (k j)) i <;> cases hb : pattern D z h i <;>
      norm_num [ha,hb] at hj <;> rfl
  obtain ⟨j,hj⟩ := he.exists
  exact ⟨k j,funext hj⟩

/-- Measurability of the objective is required only for fixed candidates.
The second hypothesis excludes penalties that distinguish candidates
with identical scores on the sample. -/
theorem measurable_fit (hne : T.Nonempty) (hs : PointwiseMeasurable (D.score '' T))
    {Q : (Fin n → Z) → I → ℝ}
    (hm : ∀ h ∈ T, Measurable fun z => Q z h)
    (he : ∀ (z : Fin n → Z), ∀ f ∈ T, ∀ g ∈ T,
      (∀ i, D.score f (z i) = D.score g (z i)) → Q z f = Q z g) :
    Nonempty (RestrictedFit T Q) := by
  obtain ⟨f,hf⟩ := countable_patterns D hne hs
  have hq (z : Fin n → Z) (a : I) (ha : a ∈ T) (b : I) (hb : b ∈ T)
      (h : pattern D z a = pattern D z b) : Q z a = Q z b := by
    refine he z a ha b hb fun i => ?_
    rw [score_pattern D z a i,score_pattern D z b i,h]
  refine RestrictedFit.of_list f (fun k => hm _ (f k).property) ?_ ?_
  · intro z
    have representative (a : Fin n → Bool) : ∃ k : ℕ, ∀ l,
        pattern D z (f l) = a → Q z (f k) = Q z (f l) := by
      by_cases h : ∃ l, pattern D z (f l) = a
      · obtain ⟨k,hk⟩ := h
        exact ⟨k,fun l hl => hq _ _ (f k).property _ (f l).property (hk.trans hl.symm)⟩
      · exact ⟨0,fun l hl => (h ⟨l,hl⟩).elim⟩
    choose r hr using representative
    refine (Set.finite_range fun a => Q z (f (r a))).subset ?_
    rintro _ ⟨l,rfl⟩
    exact ⟨_,hr _ l rfl⟩
  · intro z h hh
    obtain ⟨k,hk⟩ := hf n z h hh
    exact ⟨k,hq _ _ (f k).property _ hh hk⟩

/-- Equivalent version for a loss given as a measurable function of the
sample at each of the finitely many binary vectors. -/
theorem measurable_fit_binary (hne : T.Nonempty) (hs : PointwiseMeasurable (D.score '' T))
    {L : (Fin n → Z) → (Fin n → Bool) → ℝ}
    (hm : ∀ a, Measurable fun z => L z a) :
    Nonempty (RestrictedFit T fun z h => L z (pattern D z h)) := by
  refine measurable_fit D hne hs ?_ ?_
  · intro h _
    have hL : Measurable fun x : (Fin n → Z) × (Fin n → Bool) => L x.1 x.2 :=
      measurable_from_prod_countable_left hm
    exact hL.comp (measurable_id.prodMk (pattern_meas D h))
  · intro z f _ g _ he
    apply congrArg (L z)
    funext i
    specialize he i
    rw [score_pattern D z f i,score_pattern D z g i,sub_left_inj] at he
    cases ha : pattern D z f i <;> cases hb : pattern D z g i <;>
      norm_num [ha,hb] at he <;> rfl

end
end AHT.Power
