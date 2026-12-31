import AHT.Applications.Engel.Tail

/-! For any realized nonempty scan, pointwise upper bounds on the
statistics induce an adjusted p-value lower bound. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel
open GammaLaw

variable {ι : Type} {I : Finset ι} (hI : I.Nonempty) (D : ι → ℝ)
    (hd : ∀ j ∈ I, 0 < D j)

def adjusted (W : ι → ℝ) :=
  min 1 (I.card * I.inf' hI (fun j => pvalue (D j) (W j)))

include hd in
theorem lower {W U : ι → ℝ} (h : ∀ j ∈ I, W j ≤ U j) :
    adjusted hI D U ≤ adjusted hI D W := by
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.le_inf'
  intro i hi
  exact (Finset.inf'_le _ hi).trans (pvalue_anti (hd i hi) (h i hi))

include hd in
theorem adjusted_reject {α : ℝ} (ha : 0 < α) (ha' : α < 1) (W : ι → ℝ) :
    adjusted hI D W ≤ α ↔ ∃ j, ∃ hj : j ∈ I,
      (canonical (Real.sqrt_pos.mpr (hd j hj))).critical (α/I.card) ≤ W j := by
  have hp : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  have h₀ : 0 < α/(I.card:ℝ) := by positivity
  have h₁ : α/(I.card:ℝ) < 1 := by
    rw [div_lt_iff₀ hp,one_mul]
    exact ha'.trans_le (by exact_mod_cast Finset.card_pos.mpr hI)
  rw [adjusted,min_le_iff,or_iff_right ha'.not_ge,mul_comm,← le_div_iff₀ hp]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hI (fun j => pvalue (D j) (W j))
    rw [he] at h
    exact ⟨j,hj,(reject_iff (hd j hj) h₀ h₁ _).mp h⟩
  · rintro ⟨j,hj,h⟩
    exact (Finset.inf'_le _ hj).trans ((reject_iff (hd j hj) h₀ h₁ _).mpr h)

end AHT.Applications.Engel
