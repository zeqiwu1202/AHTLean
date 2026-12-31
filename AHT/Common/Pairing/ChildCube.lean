import AHT.Common.Pairing.Coding
import AHT.Common.Support.Chart

/-! # Equal-mass child cubes with explicit affine maps -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.LowerBound.Bump
open scoped ENNReal

variable {d q : ℕ} (hq : 1 < q)

def box (j : Fin d → Fin q) : Box d where
  a := fun k => (j k).val / (q:ℝ)
  b := fun k => ((j k).val+1) / (q:ℝ)
  lt k := (div_lt_div_iff_of_pos_right (show 0 < (q:ℝ) by exact_mod_cast Nat.zero_lt_of_lt hq)).mpr (lt_add_one _)

theorem unit_eq (d : ℕ) : volume.restrict (Box.unit d).region = uniformCube d :=
  (Box.unit d).same_law

theorem change_eq (j : Fin d → Fin q) :
    (⇑((Box.unit d).change (box hq j))) = rescale j := by
  funext x k
  rw [Box.change_apply]
  simp only [Box.unit,box,Pi.zero_apply,Pi.one_apply,rescale]
  ring

theorem box_sub (j : Fin d → Fin q) : (box hq j).region ⊆ cube d := by
  intro x hx
  refine ⟨fun k => ?_,fun k => ?_⟩
  · exact (show 0 ≤ ((j k).val:ℝ) / q by positivity).trans (hx k trivial).1.le
  · have h : ((j k).val:ℝ)+1 ≤ q := by exact_mod_cast (j k).isLt
    exact (hx k trivial).2.le.trans ((div_le_one (by positivity : 0 < (q:ℝ))).mpr h)

theorem box_disjoint : Pairwise (fun i j : Fin d → Fin q =>
    Disjoint (box hq i).region (box hq j).region) := by
  intro i j hij
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  have h (a b : Fin d → Fin q) (ha : x ∈ (box hq a).region)
      (hb : x ∈ (box hq b).region) (hab : a k < b k) : False := by
    have hh : ((a k).val:ℝ)+1 ≤ (b k).val := by exact_mod_cast hab
    exact (not_lt.mpr (div_le_div_of_nonneg_right hh (Nat.cast_nonneg q)))
      ((hb k trivial).1.trans (ha k trivial).2)
  rcases lt_or_gt_of_ne hk with hlt|hlt
  · exact h i j hi hj hlt
  · exact h j i hj hi hlt

theorem box_mass (j : Fin d → Fin q) :
    volume (box hq j).region = ((Fintype.card (Fin d → Fin q) : ℝ≥0∞))⁻¹ := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  rw [Box.volume_eq,Real.volume_Icc_pi]
  have he (k : Fin d) : (box hq j).b k - (box hq j).a k = (q:ℝ)⁻¹ := by
    simp only [box]; ring
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast,Nat.cast_pow,ENNReal.inv_pow]

theorem box_transport (j : Fin d → Fin q) :
    MeasurePreserving (rescale j) (uniformCube d)
      ((Box.unit d).jacobian (box hq j) • volume.restrict (box hq j).region) := by
  have ht := ((Box.unit d).transport (box hq j)).restrict_preimage
    (box hq j).opened.measurableSet
  rw [Box.preimage,unit_eq,Measure.restrict_smul,change_eq] at ht
  exact ht

theorem box_cancel (j : Fin d → Fin q) :
    ((Fintype.card (Fin d → Fin q) : ℝ≥0∞))⁻¹ *
      (Box.unit d).jacobian (box hq j) = 1 := by
  have he := (box_transport hq j).measure_preimage
    (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ,measure_univ,Measure.smul_apply,Measure.restrict_apply_univ,
    smul_eq_mul,box_mass] at he
  exact (mul_comm _ _).trans he.symm

end
end AHT.Common.Pairing.Grid
