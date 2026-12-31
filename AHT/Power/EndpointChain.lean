import AHT.Power.ChainSums
import Mathlib.Probability.Moments.Basic

/-!
# Chaining the lower endpoints for the canonical process

This reduction separates the single-pair tail problem from the union
over all paths. It uses one tail charge per occupied child and a second
moment bound for the finitely many coarsest endpoints.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {H : Set (X → ℝ)}
  {D q x C : ℝ}

theorem markov_square (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ}
    (hi : Integrable (fun ω => (f ω)^2) P) (h : ∫ ω, (f ω)^2 ∂P ≤ C) (hx : 0 < x) :
    P.real {ω | x < |f ω|} ≤ C / x^2 := by
  have hm := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (x^2)).trans h
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans ((le_div_iff₀' (by positivity)).mpr hm)
  intro ω hω
  change x^2 ≤ (f ω)^2
  exact (pow_le_pow_left₀ hx.le (le_of_lt hω) 2).trans (sq_abs _).le

def edgeConstant (D q : ℝ) := |D| + 3 + 2*(2^q/(2^q-1))

/-- With x ≥ 1 this is the choice C₁ x (1 + ηₖ^(-q)) at k=i+1. -/
def edgeTime (D q x : ℝ) (i : ℕ) :=
  edgeConstant D q * max 1 x * (1 + eta (i+1) ^ (-q))

theorem edge_pos (D : ℝ) (hq : 0 < q) (x : ℝ) :
    0 < edgeConstant D q * max 1 x := by
  have ht := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hq)
  unfold edgeConstant
  positivity

theorem edgeTime_pos (D : ℝ) (hq : 0 < q) (x : ℝ) (i : ℕ) :
    0 < edgeTime D q x i :=
  mul_pos (edge_pos D hq x) (add_pos one_pos (Real.rpow_pos_of_pos (eta_pos _) _))

theorem edgeTime_upper (D : ℝ) (hq : 0 < q) (x : ℝ) (i : ℕ) :
    edgeTime D q x i ≤ 2 * (edgeConstant D q * max 1 x) * eta (i+1) ^ (-q) := by
  have h1 := one_le_weight (eta_pos (i+1)) (eta_le_one (i+1)) hq.le
  unfold edgeTime
  linarith [mul_le_mul_of_nonneg_left h1 (edge_pos D hq x).le]

theorem edgeTime_lower (D : ℝ) (hq : 0 < q) (x : ℝ) (i : ℕ) :
    D * eta (i+1) ^ (-q) + x + 2*i + 2 ≤ edgeTime D q x i := by
  have h := (levelSum_lower hq.le (i+1)).trans (levelSum_upper hq (i+1))
  push_cast at h
  have he := one_le_weight (eta_pos (i+1)) (eta_le_one (i+1)) hq.le
  have ht := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hq)
  have hc : 1 ≤ edgeConstant D q := by
    unfold edgeConstant
    linarith [abs_nonneg D,show (0:ℝ) ≤ 2^q/(2^q-1) by positivity]
  have hh : edgeConstant D q ≤ edgeConstant D q * max 1 x :=
    le_mul_of_one_le_right (by linarith) (le_max_left _ _)
  have hx := (le_max_right 1 x).trans (le_mul_of_one_le_left (by positivity) hc)
  have h1 := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ eta (i+1) ^ (-q))
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith : 0 ≤ eta (i+1) ^ (-q))
  unfold edgeTime edgeConstant at *
  linarith

namespace Tree

variable (T : Tree H) (P : Measure Ω) [IsFiniteMeasure P] (U : Ω → (X → ℝ) → ℝ)

def lower (i : ℕ) (f : H) := (T.band i f).lo

theorem lower_mem (i : ℕ) (f : H) : T.lower i f ∈ T.extended :=
  Or.inr (T.endpoint_mem i f false)

theorem lower_step (i : ℕ) (f : H) :
    T.lower i f ≤ T.lower (i+1) f ∧ ∀ z, T.lower (i+1) f z - T.lower i f z ≤ eta i := by
  refine ⟨(T.nested (Nat.le_succ i) f).1, fun z => ?_⟩
  exact (sub_le_sub (((T.member (i+1) f).1 z).trans ((T.member i f).2 z)) le_rfl).trans
    (T.width i f z)

theorem lower_eq {f g : H} {j k : ℕ} (hj : j ≤ k) (h : T.node k f = T.node k g) :
    T.lower j f = T.lower j g := congrArg Bracket.lo (T.band_eq (T.ancestor_eq hj h))

def initialBad (x : ℝ) : Set Ω := {ω | ∃ f, x < |U ω (T.lower 0 f)|}

theorem initial_bound (hC : 0 ≤ C) (hx : 0 < x) (hD : Real.log (Fintype.card (T.Node 0)) ≤ D)
    (hi : ∀ f, Integrable (fun ω => (U ω (T.lower 0 f))^2) P)
    (h : ∀ f, ∫ ω, (U ω (T.lower 0 f))^2 ∂P ≤ C) :
    P.real (T.initialBad U x) ≤ Real.exp D * (C/x^2) := by
  let E (t : T.Node 0) := {ω | x < |U ω (T.lower 0 (T.rep 0 t))|}
  have hsub : T.initialBad U x ⊆ ⋃ t, E t := by
    rintro ω ⟨f,hf⟩
    apply Set.mem_iUnion.mpr
    refine ⟨T.node 0 f, ?_⟩
    simpa only [E, Set.mem_setOf_eq,T.lower_eq le_rfl (T.node_rep _ (T.node 0 f))] using hf
  have he (t : T.Node 0) : P.real (E t) ≤ C / x^2 := markov_square P (hi _) (h _) hx
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun t _ => he t)).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases hp : 0 < (Fintype.card (T.Node 0) : ℝ)
  · exact (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr hD)
  · exact (not_lt.mp hp).trans (Real.exp_pos _).le

def edgeBad (i : ℕ) (v : ℝ) : Set Ω :=
  {ω | ∃ f, v < |U ω (T.lower (i+1) f) - U ω (T.lower i f)|}

theorem edge_bound (hq : 0 < q) {v : ℝ} (i : ℕ)
    (ht : Real.log (Fintype.card (T.Node (i+1))) ≤ D * eta (i+1) ^ (-q))
    (hi : ∀ f, P.real {ω | v < |U ω (T.lower (i+1) f) - U ω (T.lower i f)|} ≤
      2 * Real.exp (1 - edgeTime D q x i)) :
    P.real (T.edgeBad U i v) ≤ Real.exp (-x - 2*i) := by
  let E (t : T.Node (i+1)) := {ω | v < |U ω (T.lower (i+1) (T.rep (i+1) t)) -
    U ω (T.lower i (T.rep (i+1) t))|}
  have hsub : T.edgeBad U i v ⊆ ⋃ t, E t := by
    rintro ω ⟨f,hf⟩
    apply Set.mem_iUnion.mpr
    refine ⟨T.node (i+1) f, ?_⟩
    have hh := T.node_rep _ (T.node (i+1) f)
    simpa only [E,Set.mem_setOf_eq,T.lower_eq le_rfl hh,T.lower_eq (Nat.le_succ i) hh] using hf
  have he (t : T.Node (i+1)) : P.real (E t) ≤ Real.exp (-(edgeTime D q x i - 2)) := by
    refine (hi (T.rep _ t)).trans ?_
    rw [show -(edgeTime D q x i - 2) = 1 + (1-edgeTime D q x i) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((entropy_union P E ht he).trans (Real.exp_le_exp.mpr ?_))
  linarith [edgeTime_lower D hq x i]

omit [MeasurableSpace Ω] in
theorem telescope (f : H) (ω : Ω) (L : ℕ) :
    U ω f.val = U ω f.val - U ω (T.lower L f) + U ω (T.lower 0 f) +
      ∑ i ∈ Finset.range L, (U ω (T.lower (i+1) f) - U ω (T.lower i f)) := by
  rw [Finset.sum_range_sub (fun i => U ω (T.lower i f))]
  ring

/-- Conditional on the single-edge tails and the coarsest second moment,
this controls every path, independent of how the final depth was chosen. -/
theorem endpoint_probability (hq : 0 < q) (L : ℕ) (v : ℕ → ℝ) (hx : 0 < x) (hC : 0 ≤ C)
    (ht : ∀ i, Real.log (Fintype.card (T.Node i)) ≤ D * eta i ^ (-q))
    (hi : ∀ f, Integrable (fun ω => (U ω (T.lower 0 f))^2) P)
    (h : ∀ f, ∫ ω, (U ω (T.lower 0 f))^2 ∂P ≤ C)
    (he : ∀ i < L, ∀ f,
      P.real {ω | v i < |U ω (T.lower (i+1) f) - U ω (T.lower i f)|} ≤
      2 * Real.exp (1 - edgeTime D q x i)) :
    P.real {ω | ∃ f, x + ∑ i ∈ Finset.range L, v i < |U ω (T.lower L f)|} ≤
      Real.exp D * (C/x^2) + 2 * Real.exp (-x) := by
  let E := fun i => T.edgeBad U i (v i)
  have hsub : {ω | ∃ f, x + ∑ i ∈ Finset.range L, v i < |U ω (T.lower L f)|} ⊆
      T.initialBad U x ∪ ⋃ i ∈ Finset.range L, E i := by
    rintro ω ⟨f,hf⟩
    by_contra hn
    have h₀ : |U ω (T.lower 0 f)| ≤ x := le_of_not_gt (fun h => hn (.inl ⟨f,h⟩))
    have hi' (i : ℕ) (hmem : i ∈ Finset.range L) :
        |U ω (T.lower (i+1) f) - U ω (T.lower i f)| ≤ v i :=
      le_of_not_gt (fun he' => hn (.inr (Set.mem_iUnion₂.mpr ⟨i,hmem,f,he'⟩)))
    have hu := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hi')
    have hz := (abs_add_le _ _).trans (add_le_add h₀ hu)
    rw [Finset.sum_range_sub (fun i => U ω (T.lower i f)), add_sub_cancel] at hz
    exact (not_lt_of_ge hz) hf
  have h₀ : Real.log (Fintype.card (T.Node 0)) ≤ D := by simpa [eta] using ht 0
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (T.initial_bound P U hC hx h₀ hi h) ?_))
  refine (measureReal_biUnion_finset_le _ _).trans (le_trans ?_ (exp_level_sum x L))
  exact Finset.sum_le_sum fun i hm => T.edge_bound P U hq i (ht _) (he i (Finset.mem_range.mp hm))

end Tree
end
end AHT.Power
