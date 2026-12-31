import AHT.Power.Chain
import Mathlib.MeasureTheory.Measure.Real

/-!
# Simultaneous bounds over shells of moments

Every probability is the real-valued outer measure induced by a finite
measure. In particular the argument can work with an uncountable class.
The fixed-vector inequality and vector remainder are separate statements.
-/

namespace AHT.Power

noncomputable section

open MeasureTheory

variable {X Ω E : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {H : Set (X → ℝ)}
  [NormedAddCommGroup E] {R F ε q D u : ℝ}

/-- Failure probability after charging for the number of nodes. -/
theorem entropy_union {ι : Type*} [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    (events : ι → Set Ω) {a t : ℝ} (hc : Real.log (Fintype.card ι) ≤ a)
    (he : ∀ i, P.real (events i) ≤ Real.exp (-t)) :
    P.real (⋃ i, events i) ≤ Real.exp (a-t) := by
  apply (measureReal_iUnion_fintype_le _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_eq_add_neg, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  by_cases hp : 0 < (Fintype.card ι : ℝ)
  · exact (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr hc)
  · exact (not_lt.mp hp).trans (Real.exp_pos _).le

theorem exp_level_sum (u : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, Real.exp (-u - 2*i) ≤ 2 * Real.exp (-u) := by
  have hh (n : ℕ) : ∑ i ∈ Finset.range n, Real.exp (-u - 2*i) +
      2 * Real.exp (-u - 2*n) ≤ 2 * Real.exp (-u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, show -u-2*((n : ℝ)+1) = (-u-2*n) + -2 by ring,
        Real.exp_add]
      have h : Real.exp (-2) ≤ 1/2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 2])
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-u - 2*n)).le
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans (hh L)

def budget (A q R u : ℝ) (i : ℕ) := A * scale R i ^ (-q) + u + 2*i

theorem budget_ge (hA : 0 ≤ D) (hR : 0 < R) (q : ℝ) (hu : 1 ≤ u) (i : ℕ) :
    1 ≤ budget D q R u i := by
  have hp := scale_pos hR i
  unfold budget
  exact hu.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

variable (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → H → E →+ ℝ) (B : ℝ → ℝ)

/-- A deterministic-vector tail inequality uniform in the score index. -/
def fixedBad (v : E) (t : ℝ) : Set Ω := {ω | ∃ f, ‖v‖ * B t < |Y ω f v|}

def vectorBad (κ : ℝ) : Set Ω := {ω | ∃ f v, ‖v‖ * κ < |Y ω f v|}

def shellBad (μ : H → E) (R a : ℝ) : Set Ω :=
  {ω | ∃ f ∈ shell μ R, a < |Y ω f (μ f)|}

namespace Tree

variable (T : Tree H) (μ : H → E)

def badLevel (k : ℕ) (t : ℕ → ℝ) (R : ℝ) (i : ℕ) : Set Ω :=
  ⋃ j : T.Node (k+i), fixedBad Y B (T.step (shell μ R) μ k i (T.rep (k+i) j)) (t i)

theorem badLevel_prob {A : ℝ} {k : ℕ} (hA : 0 ≤ A) (hR : 0 < R) (hu : 1 ≤ u)
    (hc : ∀ i, Real.log (Fintype.card (T.Node (k+i))) ≤ A * scale R i ^ (-q))
    (hdir : ∀ v t, 1 ≤ t → P.real (fixedBad Y B v t) ≤ Real.exp (-t)) (i : ℕ) :
    P.real (T.badLevel Y B μ k (budget A q R u) R i) ≤ Real.exp (-u - 2*i) := by
  refine (entropy_union P _ (hc i) (fun _ => hdir _ _ (budget_ge hA hR q hu i))).trans ?_
  apply Real.exp_le_exp.mpr
  unfold budget
  linarith

omit [MeasurableSpace Ω] in
theorem shellBad_subset {k L : ℕ} (t : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hF : 0 ≤ F) (hs : Start F R k) (he : scale R L ≤ ε)
    (hl : MomentLipschitz μ F) (hb : ∀ i, 0 ≤ B (t i)) :
    shellBad Y μ R ((∑ i ∈ Finset.range (L+1), 8 * scale R i * B (t i)) + ε * κ) ⊆
      (⋃ i ∈ Finset.range (L+1), T.badLevel Y B μ k t R i) ∪ vectorBad Y κ := by
  rintro ω ⟨f,hf,hbad⟩
  by_contra hh
  have hstep (i : ℕ) (hi : i ∈ Finset.range (L+1)) :
      |Y ω f (T.step (shell μ R) μ k i f)| ≤ 8 * scale R i * B (t i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (T.step_norm μ hs hF hl i hf) (hb i))
    by_contra! hn
    apply hh
    refine Or.inl (Set.mem_iUnion₂.mpr ⟨i,hi,Set.mem_iUnion.mpr ⟨T.node (k+i) f, f, ?_⟩⟩)
    rw [T.step_eq _ μ (T.node_rep (k+i) (T.node (k+i) f))]
    exact hn
  have hr : |Y ω f (μ f - μ (T.pick (shell μ R) (k+L) f))| ≤ ε * κ := by
    have hn := (T.approx (shell μ R) μ hl (k+L) f).trans ((hs.width hF L).trans he)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hκ)
    exact le_of_not_gt fun h => hh (.inr ⟨f,_,h⟩)
  apply (not_lt_of_ge _ hbad)
  rw [T.decomposition (shell μ R) μ k L f]
  rw [map_add, map_sum]
  exact (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep)) hr)

/-- The shell bound before evaluating the deterministic sums. The vector
remainder event is shared by every radius. -/
theorem shell_probability {k L : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hF : 0 ≤ F) (hR : 0 < R) (hs : Start F R k) (he : scale R L ≤ ε)
    (hl : MomentLipschitz μ F) (hD : 0 ≤ D) (hq : 0 < q) (hu : 1 ≤ u)
    (ht : ∀ j, Real.log (Fintype.card (T.Node j)) ≤ D * eta j ^ (-q))
    (hb : ∀ t, 1 ≤ t → 0 ≤ B t)
    (hdir : ∀ v t, 1 ≤ t → P.real (fixedBad Y B v t) ≤ Real.exp (-t)) :
    let t := budget (D * (2 * (1+F)) ^ q) q R u
    P.real (shellBad Y μ R
      ((∑ i ∈ Finset.range (L+1), 8 * scale R i * B (t i)) + ε * κ)) ≤
      2 * Real.exp (-u) + P.real (vectorBad Y κ) := by
  intro t
  have hA : 0 ≤ D * (2 * (1+F)) ^ q := by positivity
  have hsub := T.shellBad_subset Y B μ t hκ hF hs he hl (fun i => hb _ (budget_ge hA hR q hu i))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add_left ?_ _))
  refine (measureReal_biUnion_finset_le _ _).trans (le_trans ?_ (exp_level_sum u (L+1)))
  exact Finset.sum_le_sum fun i _ => T.badLevel_prob P Y B μ hA hR hu
    (hs.log_card hR hF hD hq T ht) hdir i

end Tree
end
end AHT.Power
