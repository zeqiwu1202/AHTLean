import AHT.Common.Pairing.Mixed

/-! # Mixed representatives preserve both local coefficient conditions -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory AHT.Common.Support AHT.Common.Kernel AHT.LowerBound.Bump Tree

variable {d u n κ : ℕ} {ι : Type} (e : ι ≃ (Fin d → Fin (2^u))) (hq : 1 < 2^u)

include hq in
theorem mixed_forms [NeZero d] [Fintype ι] (i : ι) (hi : i ≠ origin e)
    {c : ℝ} (hc : c ≠ 0) {f : Fin n → Point d → ℝ} (hf : ∀ j, Admissible (f j)) :
    ∃ g : Fin n → Point d → ℝ, (∀ j, Admissible (g j)) ∧
      (∀ j, ⇑(mixed u c (hf j).l2) =ᵐ[uniformCube d] g j) ∧
      ∀ s κ, (FreeOn e κ (picked (s := s) i) f → FreeOn e κ (picked (s := s) i) g) ∧
             (TestOn e κ (picked (s := s) i) f → TestOn e κ (picked (s := s) i) g) := by
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at hq
  choose g hg hrep using fun j => mixed_representative hu c (hf j)
  refine ⟨g,hg,hrep,fun s κ => ?_⟩
  have ha : ChildAffine e (picked (s := s) i) c f g := by
    intro p b
    let T := inCell_preserves_null e hq (picked i p)
    let v := (hf b).l2
    obtain ⟨a,ha⟩ := constant_average e hq i hi (List.ofFn p) v
    refine ⟨(1-c)*a,?_⟩
    filter_upwards [T.ae (hrep b),T.ae (mixed_apply u c v),T.ae (hf b).coe_l2,ha]
      with x hx hy hz hw
    exact hx.symm.trans (hy.trans (congrArg₂ (·+·)
      (congrArg (c * ·) hz) (congrArg ((1-c) * ·) hw)))
  constructor
  · intro h
    apply h.affine hc ha
    intro j hj
    have hh : ∀ᵐ x ∂uniformCube d, (hf j).l2 x = 1 :=
      ((hf j).coe_l2.and hj).mono fun _ hx => hx.1.trans hx.2
    have he := hrep j
    rw [mixed_one u c _ hh] at he
    exact (he.and hh).mono fun _ hx => hx.1.symm.trans hx.2
  · intro h
    exact h.affine hc ha fun j => (integral_congr_ae (hrep j).symm).trans
      ((mixed_integral u c _).trans (integral_congr_ae (hf j).coe_l2))

end
end AHT.Common.Pairing.Grid
