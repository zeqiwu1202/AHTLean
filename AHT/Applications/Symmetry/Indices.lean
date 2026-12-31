import AHT.Common.Spline.Products

/-! Block permutations of the competitor data, with the own-good
coordinates fixed. The group label can have unequal fiber sizes. -/
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C] [DecidableEq C]
    [Fintype G] [DecidableEq G]

abbrev Coord (p v : ℕ) (C : Type) := Fin p ⊕ (C × Fin v)
abbrev Multi (p v : ℕ) (C : Type) := Coord p v C → ℕ
abbrev Data (p v : ℕ) (C : Type) := Coord p v C → ℝ

def good : Coord p v C → Option C
  | .inl _ => none
  | .inr (c,_) => some c

def block (p v : ℕ) (σ : Equiv.Perm C) : Equiv.Perm (Coord p v C) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _))

def move {X : Type} (σ : Equiv.Perm C) (x : Coord p v C → X) :=
  x ∘ block p v σ

omit [Fintype C] [DecidableEq C] in
theorem move_comp {X : Type} (σ τ : Equiv.Perm C) (x : Coord p v C → X) :
    move τ (move σ x) = move (τ.trans σ) x := by
  funext i
  cases i <;> rfl

omit [Fintype C] [DecidableEq C] in
theorem move_inverse {X : Type} (σ : Equiv.Perm C) (x : Coord p v C → X) :
    move σ.symm (move σ x) = x := by
  rw [move_comp]
  funext i
  rcases i with i|⟨c,i⟩
  · rfl
  change x (.inr (σ (σ.symm c),i)) = _
  rw [σ.apply_symm_apply]

omit [Fintype C] [DecidableEq C] in
theorem move_injective {X : Type} (σ : Equiv.Perm C) :
    Function.Injective (move (X := X) (p := p) (v := v) σ) := by
  intro x y h
  rw [← move_inverse σ x,h,move_inverse]

def labelPreserving (g : C → G) (σ : Equiv.Perm C) := ∀ c, g (σ c) = g c

omit [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G] in
theorem labelPreserving.inverse {g : C → G} {σ : Equiv.Perm C}
    (h : labelPreserving g σ) : labelPreserving g σ.symm := by
  intro c
  exact ((h (σ.symm c)).symm.trans (congrArg g (σ.apply_symm_apply c)))

def orbit (g : C → G) (k : Multi p v C) : Finset (Multi p v C) := by
  classical
  exact (univ.filter (labelPreserving g)).image fun σ => move σ k

omit [Fintype G] [DecidableEq G]
variable {g : C → G} {k l : Multi p v C}

theorem mem_orbit : l ∈ orbit g k ↔ ∃ σ, labelPreserving g σ ∧ move σ k = l := by
  classical
  simp [orbit]

theorem own : k ∈ orbit g k := by
  refine mem_orbit.mpr ⟨Equiv.refl C,fun _ => rfl,?_⟩
  funext i
  cases i <;> rfl

theorem orbit_move (hl : l ∈ orbit g k) {σ : Equiv.Perm C} (h : labelPreserving g σ) :
    move σ l ∈ orbit g k := by
  obtain ⟨τ,hτ,rfl⟩ := mem_orbit.mp hl
  exact mem_orbit.mpr ⟨σ.trans τ,fun c => (hτ _).trans (h c),(move_comp _ _ _).symm⟩

theorem orbit_eq (hl : l ∈ orbit g k) : orbit g l = orbit g k := by
  have aux {u z : Multi p v C} (h : u ∈ orbit g z) : orbit g u ⊆ orbit g z := by
    intro w hw
    obtain ⟨σ,hσ,rfl⟩ := mem_orbit.mp hw
    exact orbit_move h hσ
  refine Subset.antisymm (aux hl) (aux ?_)
  obtain ⟨σ,hσ,rfl⟩ := mem_orbit.mp hl
  exact mem_orbit.mpr ⟨σ.symm,hσ.inverse,move_inverse _ _⟩

omit [DecidableEq C]

def weight (k : Multi p v C) := ∑ i, BRS.weight 2 (k i)

def oneGood (k : Multi p v C) :=
  ∀ i j, k i ≠ 0 → k j ≠ 0 → good i = good j

def accepted (L : ℕ) (k : Multi p v C) :=
  weight k ≤ L ∧ (¬ oneGood k → weight k ≤ L-1)

theorem weight_move (σ : Equiv.Perm C) (k : Multi p v C) :
    weight (move σ k) = weight k :=
  Fintype.sum_equiv (block p v σ) _ _ fun _ => rfl

omit [Fintype C] in
theorem one_move (σ : Equiv.Perm C) (h : oneGood k) : oneGood (move σ k) := by
  intro i j hi hj
  have he := h (block p v σ i) (block p v σ j) hi hj
  rcases i with i|⟨i,a⟩ <;> rcases j with j|⟨j,b⟩ <;>
    simp [block,good] at he ⊢
  exact he

theorem accepted_move (σ : Equiv.Perm C) (h : accepted L k) : accepted L (move σ k) := by
  rw [accepted,weight_move]
  exact ⟨h.1,fun hn => h.2 (mt (one_move σ) hn)⟩

theorem accepted_mono {K : ℕ} (h : accepted L k) (hl : L ≤ K) : accepted K k :=
  ⟨h.1.trans hl,fun hs => (h.2 hs).trans (Nat.sub_le_sub_right hl _)⟩

end AHT.Applications.Symmetry
