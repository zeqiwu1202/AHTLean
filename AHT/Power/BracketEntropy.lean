import AHT.Power.NestedBrackets

/-!
# Entropy of nested partitions and their endpoints

Every level is finite. A bracket at a given level covers all finer endpoints
in its subtree. To cover earlier endpoints it suffices to add one singleton
per side and earlier level for each current node.
-/

namespace AHT.Power

noncomputable section

variable {X : Type*} [MeasurableSpace X] {H : Set (X → ℝ)} {C q : ℝ}

theorem one_le_weight {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hq : 0 ≤ q) :
    1 ≤ ε ^ (-q) := by
  simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hε h1 (neg_nonpos.mpr hq)

/-- The convention for logarithmic entropy in the finite-dimensional case. -/
theorem log_entropy_as_power (hC : 0 ≤ C) (hq : 0 < q)
    (e : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : Cover H ε,
      Real.log (Fintype.card c.Index) ≤ C * Real.log (Real.exp 1 / ε)) :
    entropy H (C * (1 + 1 / q)) q := by
  intro ε hε h1
  obtain ⟨c, hc⟩ := e ε hε h1
  refine ⟨c, hc.trans ?_⟩
  rw [Real.log_div (Real.exp_pos _).ne' hε.ne', Real.log_exp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hi := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hε (-q))
  rw [Real.log_rpow hε] at hi
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have hlog : -Real.log ε ≤ ε ^ (-q) / q := (le_div_iff₀ hq).mpr (by linarith)
  linarith [one_le_weight hε h1 hq.le]

def levelSum (q : ℝ) (k : ℕ) : ℝ := ∑ j : Fin (k+1), eta j.val ^ (-q)

theorem levelSum_lower (hq : 0 ≤ q) (k : ℕ) : (k : ℝ) + 1 ≤ levelSum q k := by
  have h : ∑ _ : Fin (k+1), (1 : ℝ) ≤ levelSum q k :=
    Finset.sum_le_sum fun j _ => one_le_weight (eta_pos j.val) (eta_le_one j.val) hq
  simpa using h

theorem levelSum_identity (q : ℝ) (k : ℕ) :
    ((2 : ℝ)^q - 1) * levelSum q k = 2^q * eta k ^ (-q) - 1 := by
  induction k with
  | zero => simp [levelSum, eta]
  | succ k ih =>
    have hsum : levelSum q (k+1) = levelSum q k + eta (k+1) ^ (-q) := by
      unfold levelSum
      rw [Fin.sum_univ_castSucc]
      rfl
    have hs : eta (k+1) ^ (-q) = eta k ^ (-q) * 2^q := by
      rw [eta_succ, div_eq_mul_inv, Real.mul_rpow (eta_pos k).le (by norm_num),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        inv_inv]
    rw [hsum, hs, mul_add, ih]
    ring

theorem levelSum_upper (hq : 0 < q) (k : ℕ) :
    levelSum q k ≤ (2^q / (2^q - 1)) * eta k ^ (-q) := by
  have ht := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hq
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr ht), mul_comm, levelSum_identity]
  exact sub_le_self _ zero_le_one

theorem weight_scale (hq : 0 ≤ q) {k : ℕ} {ε : ℝ} (hε : 0 < ε) (hk : ε < 2 * eta k) :
    eta k ^ (-q) ≤ 2^q * ε ^ (-q) := by
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ε / 2)
    (by linarith : ε / 2 ≤ eta k) (neg_nonpos.mpr hq)
  rw [div_eq_mul_inv, Real.mul_rpow hε.le (by norm_num),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm] at h
  exact h

namespace Tree

variable (T : Tree H)

def Small (C q : ℝ) : Prop :=
  ∀ k, Real.log (Fintype.card (T.cover k).Index) ≤ C * eta k ^ (-q)

theorem of_entropy (e : entropy H C q) : ∃ T : Tree H, T.Small C q := by
  choose c hc using fun k => e _ (eta_pos k) (eta_le_one k)
  exact ⟨⟨c, fun k f => Classical.choose ((c k).covers _ f.property),
    fun k f => Classical.choose_spec ((c k).covers _ f.property)⟩, hc⟩

theorem card_pos (hH : H.Nonempty) (k : ℕ) : 0 < (Fintype.card (T.Node k) : ℝ) := by
  obtain ⟨f,hf⟩ := hH
  exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (T.Node k) from ⟨T.node k ⟨f,hf⟩⟩)

theorem log_card (hH : H.Nonempty) (hs : T.Small C q) (k : ℕ) :
    Real.log (Fintype.card (T.Node k)) ≤ C * levelSum q k := by
  have hi : Fintype.card (T.Node k) ≤
      Fintype.card ((j : Fin (k+1)) → (T.cover j.val).Index) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  rw [Fintype.card_pi] at hi
  apply (Real.log_le_log (T.card_pos hH k) (Nat.cast_le.mpr hi)).trans
  have hp (j : Fin (k+1)) : (Fintype.card (T.cover j.val).Index : ℝ) ≠ 0 := by
    obtain ⟨f,hf⟩ := hH
    exact_mod_cast (Fintype.card_pos_iff.mpr
      (show Nonempty (T.cover j.val).Index from ⟨T.label _ ⟨f,hf⟩⟩)).ne'
  rw [Nat.cast_prod, Real.log_prod (fun j _ => hp j), levelSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hs j.val

/-- All distinct endpoints of all realized nodes. -/
def points : Set (X → ℝ) :=
  ⋃ k, Set.range fun p : T.Node k × Bool => (T.band k (T.rep k p.1)).endpoint p.2

theorem points_countable : T.points.Countable :=
  Set.countable_iUnion fun _ => (Set.finite_range _).countable

theorem points_measurable {f : X → ℝ} (h : f ∈ T.points) : Measurable f := by
  obtain ⟨k, p, rfl⟩ := Set.mem_iUnion.mp h
  exact Bracket.endpoint_meas _ _

theorem endpoint_mem (k : ℕ) (f : H) (s : Bool) : (T.band k f).endpoint s ∈ T.points := by
  refine Set.mem_iUnion.mpr ⟨k, (T.node k f, s), ?_⟩
  exact congrArg (fun b : Bracket X => b.endpoint s) (T.band_eq (T.node_rep _ _))

def extended : Set (X → ℝ) := H ∪ T.points

def augBand (k : ℕ) (t : T.Node k) : Option (Fin k × Bool) → Bracket X
  | none => T.band k (T.rep k t)
  | some p => (T.band p.1.val (T.rep k t)).singleton p.2

def extCover (k : ℕ) {ε : ℝ} (hk : eta k ≤ ε) : Cover T.extended ε where
  Index := T.Node k × Option (Fin k × Bool)
  bracket i := T.augBand k i.1 i.2
  ordered := by
    rintro ⟨t, _ | p⟩
    · exact T.ordered _ _
    · exact le_rfl
  width := by
    rintro ⟨t, _ | p⟩ x
    · exact (T.width k (T.rep k t) x).trans hk
    · simp only [augBand, Bracket.singleton, sub_self]
      exact (eta_pos k).le.trans hk
  covers := by
    rintro f (hf | hf)
    · let g : H := ⟨f,hf⟩
      refine ⟨(T.node k g, none), ?_⟩
      simp only [augBand, T.band_eq (T.node_rep k (T.node k g))]
      exact T.member k g
    · obtain ⟨j, ⟨t,s⟩, rfl⟩ := Set.mem_iUnion.mp hf
      let g := T.rep j t
      rcases le_or_gt k j with hj | hj
      · refine ⟨(T.node k g, none), ?_⟩
        simp only [augBand, T.band_eq (T.node_rep k (T.node k g))]
        exact (T.nested hj g).endpoint (T.ordered j g) s
      · refine ⟨(T.node k g, some (⟨j,hj⟩,s)), ?_⟩
        simp only [augBand, T.band_eq (T.ancestor_eq hj.le (T.node_rep k (T.node k g)))]
        exact ⟨le_rfl, le_rfl⟩

theorem log_ext (hH : H.Nonempty) (hq : 0 < q) (hs : T.Small C q) (k : ℕ)
    {ε : ℝ} (hk : eta k ≤ ε) :
    Real.log (Fintype.card (T.extCover k hk).Index) ≤ (C+2) * levelSum q k := by
  change Real.log (Fintype.card (T.Node k × Option (Fin k × Bool))) ≤ _
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Real.log_mul (T.card_pos hH k).ne' (by positivity)]
  push_cast
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) * 2 + 1)
  linarith [T.log_card hH hs k, levelSum_lower hq.le k]

end Tree

/-- Lemma B.17. The same constant works uniformly over restricted sieves.
For each tree, its partition and width conclusions hold by construction
(`Tree.cell_disjoint`, `Tree.cell_nonempty`, `Tree.cell_cover`, `Tree.parent_unique`,
`Tree.member`, `Tree.band_eq`, `Tree.width` and `Tree.nested`). -/
theorem nested_brackets (hC : 0 ≤ C) (hq : 0 < q) (e : entropy H C q) :
    ∃ D : ℝ, 0 < D ∧ ∀ G : Set (X → ℝ), G.Nonempty → G ⊆ H → ∃ T : Tree G,
      (∀ k, Real.log (Fintype.card (T.Node k)) ≤ D * eta k ^ (-q)) ∧ entropy T.extended D q := by
  have ht := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hq
  have hd : 0 < (2 : ℝ)^q - 1 := sub_pos.mpr ht
  let B : ℝ := 2^q / (2^q - 1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(C + 2) * B * 2^q, by positivity, ?_⟩
  intro G hG hGH
  obtain ⟨T,hT⟩ := Tree.of_entropy (entropy_mono e hGH)
  refine ⟨T, ?_, ?_⟩
  · intro k
    have hc : C ≤ (C + 2) * 2^q :=
      (by linarith : C ≤ C + 2).trans (le_mul_of_one_le_right (by positivity) ht.le)
    calc
      _ ≤ C * levelSum q k := T.log_card hG hT k
      _ ≤ (C+2) * 2^q * (B * eta k ^ (-q)) :=
        mul_le_mul hc (levelSum_upper hq k) (by linarith [levelSum_lower hq.le k]) (by positivity)
      _ = _ := by ring
  · intro ε hp h1
    obtain ⟨k,hk,hk'⟩ := dyadic_scale hp h1
    refine ⟨T.extCover k hk, (T.log_ext hG hq hT k hk).trans ?_⟩
    calc
      _ ≤ (C + 2) * (B * (2^q * ε ^ (-q))) :=
        mul_le_mul_of_nonneg_left ((levelSum_upper hq k).trans
          (mul_le_mul_of_nonneg_left (weight_scale hq.le hp hk') hB.le)) (by positivity)
      _ = _ := by ring

open Filter Topology

/-- Pointwise measurability, with a countable subclass of measurable functions. -/
def PointwiseMeasurable {Z : Type*} [MeasurableSpace Z] (F : Set (Z → ℝ)) : Prop :=
  (∀ f ∈ F, Measurable f) ∧ ∃ D ⊆ F, D.Countable ∧ ∀ f ∈ F, ∃ u : ℕ → Z → ℝ,
    (∀ n, u n ∈ D) ∧ ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (f z))

/-- The countably many new scores can serve as their own approximants. -/
theorem Tree.pointwiseMeasurable_extended (T : Tree H) {Z : Type*} [MeasurableSpace Z]
    (ρ : (X → ℝ) → Z → ℝ) (h : PointwiseMeasurable (ρ '' H))
    (hρ : ∀ f, Measurable f → Measurable (ρ f)) :
    PointwiseMeasurable (ρ '' T.extended) := by
  rw [Tree.extended, Set.image_union]
  obtain ⟨hmeas,D,hD,hcount,hdense⟩ := h
  constructor
  · rintro g (hg | ⟨f,hf,rfl⟩)
    · exact hmeas _ hg
    · exact hρ _ (T.points_measurable hf)
  · refine ⟨D ∪ ρ '' T.points, Set.union_subset_union hD (Set.Subset.refl _),
      hcount.union (T.points_countable.image ρ), ?_⟩
    rintro g (hg | hg)
    · obtain ⟨u,hu,ht⟩ := hdense g hg
      exact ⟨u,fun n => Or.inl (hu n),ht⟩
    · exact ⟨fun _ => g,fun _ => Or.inr hg,fun _ => tendsto_const_nhds⟩

end
end AHT.Power
