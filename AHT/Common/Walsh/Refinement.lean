import AHT.Common.Pairing.Primitive
import AHT.Common.Spline.Grid

/-! A dyadic Walsh primitive has the same continuous representative on every
refinement of its first admissible grid. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}

def splitIndex (j : ℕ) : Fin (2^j) × Fin 2 ≃ Fin (2^(j+1)) := by
  let f (p : Fin (2^j) × Fin 2) : Fin (2^(j+1)) :=
    ⟨2*p.1.val+p.2.val,by rw [pow_succ]; omega⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [pow_succ]⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hh : 2*a.val+b.val = 2*c.val+d.val := congrArg Fin.val h
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem child_value (hm : m < 2^j) (i : Fin (2^j)) (r : Fin 2) :
    value m i = value m (splitIndex j (i,r)) := by
  unfold value product
  refine Finset.prod_bij (fun a _ => a.castSucc) ?_ ?_ ?_ ?_
  · intro a ha
    simpa [digitSet] using ha
  · intro a _ b _ h
    exact Fin.ext (congrArg (@Fin.val (j+1)) h)
  · intro b hb
    have hd := (Finset.mem_filter.mp hb).2
    exact ⟨⟨b.val,digit_lt hm hd⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩
  · intro a _
    have h : bits (splitIndex j (i,r)) a.castSucc = bits i a := by
      change (2*i.val+r.val).testBit a.castSucc.rev.val = _
      rw [show a.castSucc.rev.val = a.rev.val.succ by simp only [Fin.val_rev,Fin.val_castSucc]; omega,
        Nat.testBit_succ,Nat.mul_add_div (by decide : 0 < 2),Nat.div_eq_of_lt r.isLt,add_zero]
      rfl
    rw [h]

theorem primitive_grid (κ j m : ℕ) :
    primitive κ j m = ∑ i : Fin (2^j), value m i •
      (trunc κ (grid j i.val) - trunc κ (grid j (i.val+1))) := by
  simp [primitive,grid]

theorem primitive_succ (κ : ℕ) (hm : m < 2^j) :
    primitive κ j m = primitive κ (j+1) m := by
  have hg (a : ℕ) : grid (j+1) (2*a) = grid j a := by
    simp only [grid,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    field_simp
  rw [primitive_grid,primitive_grid,← Equiv.sum_comp (splitIndex j),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,← child_value hm,← child_value hm]
  have he (r : Fin 2) : (splitIndex j (i,r)).val = 2*i.val+r.val := rfl
  simp only [he,Fin.val_zero,Fin.val_one,add_zero,show 2*i.val+1+1 = 2*(i.val+1) by omega,hg,
    ← smul_add,sub_add_sub_cancel]

theorem refined (κ : ℕ) (hm : m < 2^j) (hle : j ≤ L) :
    primitive κ j m = primitive κ L m := by
  induction L, hle using Nat.le_induction with
  | base => rfl
  | succ n hn hi => exact hi.trans (primitive_succ κ
      (hm.trans_le (Nat.pow_le_pow_right (by decide) hn)))

end AHT.Common.Pairing.Walsh
