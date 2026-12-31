import AHT.Applications.Symmetry.Functions

/-! The two inclusion rules, and the exact level at which each
interaction sum is replaced by its individual symmetric products. -/
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C] [DecidableEq C]
    [Fintype G] [DecidableEq G]
variable {g : C → G} {r : G} {s : Finset C} {m : BRS.Index v} {k : Multi p v C}
    {S : Finset (Multi p v C)}

open scoped Classical in
def indices (p v : ℕ) (C : Type) [Fintype C] (L : ℕ) : Finset (Multi p v C) :=
  (Fintype.piFinset (fun _ => range (2*L+1))).filter (accepted L)

omit [DecidableEq C] in
theorem mem_indices : k ∈ indices p v C L ↔ accepted L k := by
  classical
  rw [indices,mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  apply Fintype.mem_piFinset.mpr
  intro i
  have h1 := (BRS.weight_bound 2 (k i)).2.1
  have h2 : BRS.weight 2 (k i) ≤ L :=
    (single_le_sum (f := fun j => BRS.weight 2 (k j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.1
  rw [mem_range]
  omega

def ordinary (p v : ℕ) (g : C → G) (L : ℕ) :=
  (indices p v C L).image (orbit g)

def included (g : C → G) (r : G) (v t L : ℕ) :=
  Eligible g r v t ∧ (L+1)/2 ≤ t ∧ t ≤ L

open scoped Classical in
def extras (p v : ℕ) (g : C → G) (L : ℕ) :=
  ((univ ×ˢ range (L+1)).filter (fun z : G × ℕ => included g z.1 v z.2 L)).image
    fun z => combined p v g z.1 z.2

def level (p v : ℕ) (g : C → G) (L : ℕ) :=
  ordinary p v g L ∪ extras p v g L

omit [Fintype G] [DecidableEq G] in
theorem mem_ordinary : S ∈ ordinary p v g L ↔ ∃ k, accepted L k ∧ orbit g k = S := by
  simp [ordinary,mem_indices]

theorem mem_extras : S ∈ extras p v g L ↔
    ∃ r t, included g r v t L ∧ combined p v g r t = S := by
  classical
  rw [extras,mem_image]
  constructor
  · rintro ⟨⟨r,t⟩,h,rfl⟩
    exact ⟨r,t,(mem_filter.mp h).2,rfl⟩
  · rintro ⟨r,t,h,rfl⟩
    exact ⟨(r,t),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le h.2.2)⟩,h⟩,rfl⟩

theorem mem_level : S ∈ level p v g L ↔
    (∃ k, accepted L k ∧ orbit g k = S) ∨
    (∃ r t, included g r v t L ∧ combined p v g r t = S) := by
  rw [level,mem_union,mem_ordinary,mem_extras]

omit [Fintype G] [DecidableEq C] in
theorem persist {K : ℕ} (h : included g r v t L) (hl : L ≤ K) (hk : K ≤ 2*t) :
    included g r v t K :=
  ⟨h.1,by omega,h.2.2.trans hl⟩

omit [Fintype G] in
theorem interaction_time (hs : s ∈ pairs g r) (ht : 0 < t) (hm : m ∈ shell v t) :
    accepted L (fill p s m) ↔ 2*t+1 ≤ L := by
  have he := BRS.mem_exact.mp hm
  have hh : ¬ oneGood (fill p s m) := interaction hs (by rw [he]; exact ht)
  rw [accepted,weight_fill hs,he]
  simp only [hh,not_false_eq_true,true_implies]
  omega

omit [Fintype G] [DecidableEq G] in
theorem ordinary_orbit :
    orbit g k ∈ ordinary p v g L ↔ accepted L k := by
  rw [mem_ordinary]
  refine ⟨?_,fun h => ⟨k,h,rfl⟩⟩
  rintro ⟨l,hl,he⟩
  have hk : k ∈ orbit g l := by rw [he]; exact own
  obtain ⟨σ,_,rfl⟩ := mem_orbit.mp hk
  exact accepted_move σ hl

omit [Fintype G] in
theorem replacement (h : Eligible g r v t) (hm : m ∈ shell v t) :
    pairSet p g r m ∈ ordinary p v g L ↔ 2*t+1 ≤ L := by
  obtain ⟨s,hs⟩ := h.pair
  have he : orbit g (fill p s m) = pairSet p g r m := pair_orbit hs p m
  rw [← he,ordinary_orbit,interaction_time hs h.1 hm]

theorem nonempty_level (h : S ∈ level p v g L) : S.Nonempty := by
  rcases mem_level.mp h with ⟨k,_,rfl⟩ | ⟨r,t,he,rfl⟩
  · exact ⟨_,own⟩
  · exact combined_ne p he.1

theorem stable_level (h : S ∈ level p v g L) : Stable g S := by
  rcases mem_level.mp h with ⟨k,_,rfl⟩ | ⟨r,t,he,rfl⟩
  · exact fun _ hσ _ hk => orbit_move hk hσ
  · exact stable_combined _ _ _ _ _

end AHT.Applications.Symmetry
