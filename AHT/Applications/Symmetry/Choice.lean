import AHT.Applications.Symmetry.Orthogonal

/-! Existence and monotonicity of the highest admissible level. One
own-good coordinate already furnishes L+1 columns, so the maximum
is over a bounded set even when the candidate budget is very small. -/
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C] [DecidableEq C]
    [Fintype G] [DecidableEq G]
variable (p v : ℕ) (g : C → G)

instance (L : ℕ) : FiniteDimensional ℝ (sieve p v g L) :=
  FiniteDimensional.span_of_finite _ ((level p v g L).finite_toSet.image _)

theorem size_mono : Monotone (size p v g) := by
  intro L K h
  rw [← size_eq,← size_eq]
  exact Submodule.finrank_mono (nested _ _ _ h)

def ownIndex (v : ℕ) (C : Type) (i : Fin p) (j : ℕ) : Multi p v C
  | .inl a => if a = i then j else 0
  | .inr _ => 0

omit [DecidableEq C] in
theorem ownIndex_accepted (i : Fin p) {j : ℕ} (hj : j ≤ L) :
    accepted L (ownIndex p v C i j) := by
  constructor
  · have hh (a : Fin p) : BRS.weight 2 (if a = i then j else 0) =
        if a = i then BRS.weight 2 j else 0 := by
      by_cases he : a = i <;> simp [he,BRS.weight_zero]
    rw [weight,Fintype.sum_sum_type]
    simpa [ownIndex,hh,BRS.weight_zero] using (BRS.weight_le 2 j).trans hj
  intro h
  exfalso
  apply h
  rintro (a|a) (b|b) ha hb <;> simp [ownIndex,good] at ha hb ⊢

theorem size_lower [NeZero p] (L : ℕ) : L+1 ≤ size p v g L := by
  let i := (0 : Fin p)
  rw [← card_range (L+1),size]
  apply card_le_card_of_injOn (fun j => orbit g (ownIndex p v C i j))
  · intro j hj
    exact mem_level.mpr (.inl ⟨_,ownIndex_accepted p v i
      (Nat.le_of_lt_succ (mem_range.mp hj)),rfl⟩)
  intro j _ k _ he
  dsimp only at he
  have h : ownIndex p v C i j ∈ orbit g (ownIndex p v C i k) := by rw [← he]; exact own
  obtain ⟨σ,_,hs⟩ := mem_orbit.mp h
  have hi := congrFun hs (.inl i)
  change (if i = i then k else 0) = (if i = i then j else 0) at hi
  simpa using hi.symm

def budget (J : ℕ) := max (size p v g 2) (J - (2*dimension p v C+1))

def admissible (J L : ℕ) := 2 ≤ L ∧ size p v g L ≤ budget p v g J

theorem initial (J : ℕ) : admissible p v g J 2 := ⟨le_rfl,le_max_left _ _⟩

open scoped Classical in
def chosen (J : ℕ) :=
  Nat.findGreatest (admissible p v g J) (budget p v g J)

variable [NeZero p]

theorem below {J : ℕ} (h : admissible p v g J L) : L ≤ budget p v g J :=
  (Nat.le_succ _).trans ((size_lower p v g L).trans h.2)

theorem chosen_spec (J : ℕ) : admissible p v g J (chosen p v g J) := by
  classical
  exact Nat.findGreatest_spec (below p v g (initial p v g J)) (initial p v g J)

theorem highest {J : ℕ} (h : admissible p v g J L) : L ≤ chosen p v g J := by
  classical
  exact Nat.le_findGreatest (below p v g h) h

theorem chosen_mono : Monotone (chosen p v g) := by
  intro j k hj
  have h := chosen_spec p v g j
  exact highest p v g ⟨h.1,h.2.trans (max_le_max le_rfl (Nat.sub_le_sub_right hj _))⟩

def restricted (J : ℕ) := sieve p v g (chosen p v g J)

theorem restricted_mono : Monotone (restricted p v g) :=
  fun _ _ h => nested _ _ _ (chosen_mono _ _ _ h)

theorem restricted_dimension (J : ℕ) :
    Module.finrank ℝ (restricted p v g J) ≤ budget p v g J := by
  rw [restricted,size_eq]
  exact (chosen_spec p v g J).2

end AHT.Applications.Symmetry
