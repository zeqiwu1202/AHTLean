import AHT.Applications.Symmetry.Indices

/-! An orbit of two equal nonzero competitor blocks is indexed by
all unordered pairs in the group. -/
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C] [DecidableEq C]
    [DecidableEq G]
variable {g : C → G} {r : G} {s u : Finset C} {m : BRS.Index v}

def group (g : C → G) (r : G) := univ.filter fun c => g c = r

def pairs (g : C → G) (r : G) := (group g r).powersetCard 2

omit [DecidableEq C] in
theorem pairs_card (g : C → G) (r : G) :
    #(pairs g r) = (#(group g r)).choose 2 := card_powersetCard _ _

omit [DecidableEq C] in
theorem mem_pairs : s ∈ pairs g r ↔ (∀ j ∈ s, g j = r) ∧ #s = 2 := by
  simp [pairs,mem_powersetCard,subset_iff,group]

omit [Fintype C] [DecidableEq G] in
theorem swap_preserves {i j : C} (he : g i = g j) :
    labelPreserving g (Equiv.swap i j) := by
  intro x
  rw [Equiv.swap_apply_def]
  split_ifs with h h <;> subst_vars <;> simp [he]

theorem pairs_move {σ : Equiv.Perm C} (h : labelPreserving g σ)
    (hs : s ∈ pairs g r) : s.image σ ∈ pairs g r := by
  obtain ⟨ha,hb⟩ := mem_pairs.mp hs
  apply mem_pairs.mpr
  refine ⟨?_,by rwa [card_image_of_injective _ σ.injective]⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact (h i).trans (ha i hi)

theorem transitive (hs : s ∈ pairs g r) (hu : u ∈ pairs g r) :
    ∃ σ : Equiv.Perm C, labelPreserving g σ ∧ s.image σ = u := by
  obtain ⟨hs,h₁⟩ := mem_pairs.mp hs
  obtain ⟨hu,h₂⟩ := mem_pairs.mp hu
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h₁
  obtain ⟨k,l,hkl,rfl⟩ := card_eq_two.mp h₂
  let σ := Equiv.swap i k
  have hσ : labelPreserving g σ :=
    swap_preserves ((hs i (by simp)).trans (hu k (by simp)).symm)
  have hτ : labelPreserving g (Equiv.swap (σ j) l) :=
    swap_preserves ((hσ j).trans ((hs j (by simp)).trans (hu l (by simp)).symm))
  have hi : σ i = k := Equiv.swap_apply_left _ _
  have hj : k ≠ σ j := by rw [← hi]; exact σ.injective.ne hij
  refine ⟨σ.trans (Equiv.swap (σ j) l),fun c => (hτ _).trans (hσ c),?_⟩
  simp [image_insert,hi,Equiv.swap_apply_of_ne_of_ne hj hkl]

def fill (p : ℕ) (s : Finset C) (m : BRS.Index v) : Multi p v C
  | .inl _ => 0
  | .inr (c,a) => if c ∈ s then m a else 0

omit [Fintype C] in
theorem move_fill (σ : Equiv.Perm C) :
    move σ (fill p s m) = fill p (s.image σ.symm) m := by
  funext x
  rcases x with i|⟨i,a⟩
  · rfl
  have he : i ∈ s.image σ.symm ↔ σ i ∈ s := by
    rw [mem_image]
    exact ⟨by rintro ⟨j,hj,rfl⟩; simpa,fun h => ⟨σ i,h,σ.symm_apply_apply i⟩⟩
  change (if σ i ∈ s then m a else 0) = _
  simp only [fill,he]

theorem weight_fill (hs : s ∈ pairs g r) (p : ℕ) (m : BRS.Index v) :
    weight (fill p s m) = 2 * BRS.total 2 m := by
  have hsum (i : C) : (∑ a : Fin v, BRS.weight 2 (if i ∈ s then m a else 0)) =
      if i ∈ s then BRS.total 2 m else 0 := by
    by_cases hi : i ∈ s <;> simp [hi,BRS.total,BRS.weight_zero]
  rw [weight,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [fill,BRS.weight_zero,sum_const_zero,zero_add,hsum]
  rw [← sum_filter,show univ.filter (· ∈ s) = s by ext; simp,
    sum_const,(mem_pairs.mp hs).2,smul_eq_mul]

omit [Fintype C] in
theorem nonzero_coord (ht : 0 < BRS.total 2 m) : ∃ a, m a ≠ 0 := by
  by_contra! h
  simp [BRS.total,h,BRS.weight_zero] at ht

theorem interaction (hs : s ∈ pairs g r) (ht : 0 < BRS.total 2 m) :
    ¬ oneGood (fill p s m) := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_pairs.mp hs).2
  obtain ⟨a,ha⟩ := nonzero_coord ht
  intro h
  have he := h (.inr (i,a)) (.inr (j,a)) (by simp [fill,ha]) (by simp [fill,ha])
  simp [good,hij] at he

theorem pair_orbit (hs : s ∈ pairs g r) (p : ℕ) (m : BRS.Index v) :
    orbit g (fill p s m) = (pairs g r).image (fun u => fill p u m) := by
  ext l
  rw [mem_orbit,mem_image]
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact ⟨_,pairs_move hσ.inverse hs,(move_fill σ).symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨σ,hσ,rfl⟩ := transitive hs hu
    exact ⟨σ.symm,hσ.inverse,move_fill _⟩

end AHT.Applications.Symmetry
