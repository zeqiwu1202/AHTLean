import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Nested bracketing partitions in the power proof

We work with pointwise bounds on real functions. The width bound holds at
every point, including points in sets of measure zero. A node is a realized
sequence of bracket labels. Its fiber is the corresponding partition cell.
-/

namespace AHT.Power

noncomputable section

variable {X : Type*} [MeasurableSpace X] {H : Set (X → ℝ)}

/-- The dyadic widths used in Lemmas B.15–B.17. -/
def eta (k : ℕ) : ℝ := (2⁻¹ : ℝ) ^ k

theorem eta_pos (k : ℕ) : 0 < eta k := by unfold eta; positivity

theorem eta_le_one (k : ℕ) : eta k ≤ 1 :=
  pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) ≤ 1)

theorem eta_succ (k : ℕ) : eta (k+1) = eta k / 2 := by
  simp only [eta, pow_succ, div_eq_mul_inv]

theorem dyadic_scale {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ k, eta k ≤ ε ∧ ε < 2 * eta k := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  have hex : ∃ k, eta k ≤ ε := ⟨n, hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize hk : Nat.find hex = k
  cases k with
  | zero => simp only [eta, pow_zero]; linarith
  | succ k =>
    have ht := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
    rw [eta_succ]
    linarith

/-- The two functions are measurable. The width and order conditions are
recorded separately so intersections are defined even for unused labels. -/
structure Bracket (X : Type*) [MeasurableSpace X] where
  lo : X → ℝ
  hi : X → ℝ
  lo_meas : Measurable lo
  hi_meas : Measurable hi

namespace Bracket

def Contains (b : Bracket X) (f : X → ℝ) : Prop := b.lo ≤ f ∧ f ≤ b.hi

def Narrow (b : Bracket X) (ε : ℝ) : Prop := ∀ x, b.hi x - b.lo x ≤ ε

def Inside (b a : Bracket X) : Prop := a.lo ≤ b.lo ∧ b.hi ≤ a.hi

def inter (a b : Bracket X) : Bracket X where
  lo x := max (a.lo x) (b.lo x)
  hi x := min (a.hi x) (b.hi x)
  lo_meas := a.lo_meas.max b.lo_meas
  hi_meas := a.hi_meas.min b.hi_meas

def endpoint (a : Bracket X) (s : Bool) : X → ℝ := if s then a.hi else a.lo

theorem endpoint_meas (a : Bracket X) (s : Bool) : Measurable (a.endpoint s) := by
  cases s
  · exact a.lo_meas
  · exact a.hi_meas

def singleton (a : Bracket X) (s : Bool) : Bracket X :=
  ⟨a.endpoint s, a.endpoint s, a.endpoint_meas s, a.endpoint_meas s⟩

theorem inter_contains {a b : Bracket X} {f : X → ℝ}
    (ha : a.Contains f) (hb : b.Contains f) : (a.inter b).Contains f :=
  ⟨fun x => max_le (ha.1 x) (hb.1 x), fun x => le_min (ha.2 x) (hb.2 x)⟩

theorem inter_inside_left (a b : Bracket X) : (a.inter b).Inside a :=
  ⟨fun _ => le_max_left _ _, fun _ => min_le_left _ _⟩

theorem inter_inside_right (a b : Bracket X) : (a.inter b).Inside b :=
  ⟨fun _ => le_max_right _ _, fun _ => min_le_right _ _⟩

theorem Inside.trans {a b c : Bracket X} (h : c.Inside b) (g : b.Inside a) : c.Inside a :=
  ⟨g.1.trans h.1, h.2.trans g.2⟩

theorem Inside.narrow {a b : Bracket X} {ε : ℝ} (h : b.Inside a) (ha : a.Narrow ε) :
    b.Narrow ε := fun x => (sub_le_sub (h.2 x) (h.1 x)).trans (ha x)

theorem Inside.endpoint {a b : Bracket X} (h : b.Inside a) (hb : b.lo ≤ b.hi)
    (s : Bool) : a.Contains (b.endpoint s) := by
  cases s
  · exact ⟨h.1, hb.trans h.2⟩
  · exact ⟨h.1.trans hb, h.2⟩

theorem oscillation {a : Bracket X} {ε : ℝ} {f g : X → ℝ}
    (hf : a.Contains f) (hg : a.Contains g) (ha : a.Narrow ε) (x : X) :
    |f x - g x| ≤ ε :=
  abs_sub_le_iff.mpr ⟨(sub_le_sub (hf.2 x) (hg.1 x)).trans (ha x),
    (sub_le_sub (hg.2 x) (hf.1 x)).trans (ha x)⟩

end Bracket

/-- A finite measurable bracketing cover. The parameter `H` is a set of functions. -/
structure Cover (H : Set (X → ℝ)) (ε : ℝ) where
  Index : Type
  [finiteIndex : Fintype Index]
  bracket : Index → Bracket X
  ordered : ∀ i, (bracket i).lo ≤ (bracket i).hi
  width : ∀ i, (bracket i).Narrow ε
  covers : ∀ f ∈ H, ∃ i, (bracket i).Contains f

attribute [instance] Cover.finiteIndex

def entropy (H : Set (X → ℝ)) (C q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : Cover H ε, Real.log (Fintype.card c.Index) ≤ C * ε ^ (-q)

/-- Assumption 3.4(ii) gives the same bound on each restricted sieve. -/
theorem entropy_mono {G : Set (X → ℝ)} {C q : ℝ} (e : entropy H C q) (h : G ⊆ H) :
    entropy G C q := by
  intro ε hp h1
  obtain ⟨c, hc⟩ := e ε hp h1
  exact ⟨{ c with covers := fun f hf => c.covers f (h hf) }, hc⟩

/-- Pick one bracket at each width for each member. We keep the assignments
fixed throughout the construction. No assumption on overlap is needed. -/
structure Tree (H : Set (X → ℝ)) where
  cover : (k : ℕ) → Cover H (eta k)
  label : (k : ℕ) → H → (cover k).Index
  labeled : ∀ k f, ((cover k).bracket (label k f)).Contains f.val

namespace Tree

variable (T : Tree H)

def history (k : ℕ) (f : H) : (j : Fin (k+1)) → (T.cover j.val).Index :=
  fun j => T.label j.val f

/-- A node is an occupied cell. -/
abbrev Node (k : ℕ) := ↥(Set.range (T.history k))

instance nodeFintype (k : ℕ) : Fintype (T.Node k) := Fintype.ofFinite _

def node (k : ℕ) : H → T.Node k := Set.rangeFactorization (T.history k)

theorem node_surj (k : ℕ) : Function.Surjective (T.node k) :=
  Set.rangeFactorization_surjective

def rep (k : ℕ) : T.Node k → H := Function.surjInv (T.node_surj k)

@[simp] theorem node_rep (k : ℕ) (t : T.Node k) : T.node k (T.rep k t) = t :=
  Function.surjInv_eq (T.node_surj k) t

theorem node_eq_iff (k : ℕ) (f g : H) :
    T.node k f = T.node k g ↔ ∀ j ≤ k, T.label j f = T.label j g := by
  constructor
  · intro h j hj
    exact congrFun (congrArg Subtype.val h) ⟨j, Nat.lt_succ_of_le hj⟩
  · intro h
    exact Subtype.ext (funext fun j => h j.val (Nat.le_of_lt_succ j.isLt))

theorem ancestor_eq {j k : ℕ} {f g : H} (hjk : j ≤ k) (h : T.node k f = T.node k g) :
    T.node j f = T.node j g := by
  apply (T.node_eq_iff j f g).mpr
  exact fun i hi => (T.node_eq_iff k f g).mp h i (hi.trans hjk)

def cell (k : ℕ) (t : T.Node k) : Set H := {f | T.node k f = t}

theorem cell_nonempty (k : ℕ) (t : T.Node k) : (T.cell k t).Nonempty :=
  ⟨T.rep k t, T.node_rep k t⟩

theorem cell_disjoint (k : ℕ) : Pairwise (fun t u => Disjoint (T.cell k t) (T.cell k u)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ => h (Eq.trans (Eq.symm h₁) h₂)

theorem cell_cover (k : ℕ) : (⋃ t, T.cell k t) = Set.univ :=
  Set.eq_univ_of_forall fun f => Set.mem_iUnion.mpr ⟨T.node k f, rfl⟩

theorem parent_unique (k : ℕ) (t : T.Node (k+1)) :
    ∃! u : T.Node k, T.cell (k+1) t ⊆ T.cell k u := by
  refine ⟨T.node k (T.rep (k+1) t), fun f hf =>
    T.ancestor_eq (Nat.le_succ k) (Eq.trans hf (T.node_rep _ _).symm), ?_⟩
  intro u hu
  exact Eq.symm (hu (show T.rep (k+1) t ∈ T.cell (k+1) t from T.node_rep _ _))

/-- Intersect only along realized paths so the resulting brackets are nonempty. -/
def band (T : Tree H) : ℕ → H → Bracket X
  | 0, f => (T.cover 0).bracket (T.label 0 f)
  | k+1, f => (band T k f).inter ((T.cover (k+1)).bracket (T.label (k+1) f))

theorem member (k : ℕ) (f : H) : (T.band k f).Contains f.val := by
  induction k with
  | zero => exact T.labeled 0 f
  | succ k ih => exact Bracket.inter_contains ih (T.labeled _ f)

theorem ordered (k : ℕ) (f : H) : (T.band k f).lo ≤ (T.band k f).hi :=
  (T.member k f).1.trans (T.member k f).2

theorem width (k : ℕ) (f : H) : (T.band k f).Narrow (eta k) := by
  cases k with
  | zero => exact (T.cover 0).width _
  | succ k => exact (Bracket.inter_inside_right _ _).narrow ((T.cover (k+1)).width _)

theorem nested {j k : ℕ} (h : j ≤ k) (f : H) : (T.band k f).Inside (T.band j f) := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | step _ ih => exact (Bracket.inter_inside_left _ _).trans ih

theorem band_eq {k : ℕ} {f g : H} (h : T.node k f = T.node k g) :
    T.band k f = T.band k g := by
  induction k with
  | zero => simp only [band, (T.node_eq_iff _ _ _).mp h 0 le_rfl]
  | succ k ih =>
    rw [band, band, ih (T.ancestor_eq (Nat.le_succ k) h),
        (T.node_eq_iff _ _ _).mp h (k+1) le_rfl]

theorem cell_diameter {k : ℕ} {f g : H} (h : T.node k f = T.node k g) (x : X) :
    |f.val x - g.val x| ≤ eta k := by
  have hmem := T.member k g
  rw [← T.band_eq h] at hmem
  exact Bracket.oscillation (T.member k f) hmem (T.width k f) x

end Tree
end
end AHT.Power
