import AHT.Common.Walsh.UniformBlocks

/-! A common branching number with sufficiently many children on both
sides. There is no compatibility requirement on the two dimensions. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}
variable {θ w u v B : ℕ}

theorem branching (κ θ d w : ℕ) [NeZero d] [NeZero w] [NeZero κ] [NeZero θ] :
    ∃ u v B : ℕ, 0 < u ∧ 0 < v ∧ 1 < B ∧ κ < 2^u ∧ θ < 2^v ∧
      2^(u*d) = B ∧ 2^(v*w) = B := by
  let r := κ+θ
  have hu : κ ≤ r*w := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right r (NeZero.pos w))
  have hv : θ ≤ r*d := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right r (NeZero.pos d))
  have hp := (NeZero.pos κ).trans_le hu
  have hm := (NeZero.pos θ).trans_le hv
  refine ⟨r*w,r*d,2^(r*w*d),hp,hm,?_,hu.trans_lt Nat.lt_two_pow_self,
    hv.trans_lt Nat.lt_two_pow_self,rfl,by rw [Nat.mul_right_comm]⟩
  exact (show 1 ≤ r*w*d from Nat.mul_pos hp (NeZero.pos d)).trans_lt Nat.lt_two_pow_self

def numbering (h : 2^(u*d) = B) : Fin B ≃ (Fin d → Fin (2^u)) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_fun,← pow_mul,h])

theorem branches (h : 1 < B) (hk : κ < 2^u) [NeZero κ] :
    Nontrivial (Fin B) ∧ 1 < 2^u := ⟨Fin.nontrivial_iff_two_le.mpr h,(show 1 ≤ κ from NeZero.pos κ).trans_lt hk⟩

end AHT.Common.Pairing.Walsh
