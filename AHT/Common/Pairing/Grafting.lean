import AHT.Common.Pairing.Moments

/-! # Grafting all selected subtrees and using the local polynomial -/

namespace AHT.Common.Pairing
noncomputable section

variable {K ι A E : Type} [DecidableEq K] [DecidableEq ι]
  [AddCommGroup E] [Module ℝ E]

namespace Tree

variable (path : K → List ι) (Z : Tree ι A → E)

def graft : List K → (K → Tree ι A) → Tree ι A → Tree ι A
  | [], _, t => t
  | i :: l, x, t => replace (path i) (graft l x t) (x i)

theorem graft_other (l : List K) (x : K → Tree ι A) (t y : Tree ι A) {i : K} (hi : i ∉ l) :
    graft path l (Function.update x i y) t = graft path l x t := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [graft,graft,Function.update_of_ne (Ne.symm hi.1),ih hi.2]

omit [DecidableEq K] in
theorem graft_self (l : List K) (t : Tree ι A) :
    graft path l (fun i => atPath t (path i)) t = t := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [graft,ih,replace_self]

variable [TopologicalSpace A]

def LocalPolynomial (l : List K) (n : ℕ) (F : C(Tree ι A,ℝ)) :=
  ∀ t, ∃ g, Poly n g ∧ (∃ z, g z ≠ 0) ∧ ∀ x, F (graft path l x t) = g (fun i => Z (x i))

end Tree
end
end AHT.Common.Pairing
