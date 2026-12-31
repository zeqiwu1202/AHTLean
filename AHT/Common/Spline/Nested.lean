import AHT.Common.Spline.Germ

/-! The nested orthonormal system used in the paper, with continuous
representatives chosen in the corresponding finite spline spaces. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule InnerProductSpace

theorem independent (κ : ℕ) [NeZero κ] : LinearIndependent ℝ (basis κ) := by
  rw [linearIndependent_iff_notMem_span]
  intro i h
  by_cases hi : i ≤ κ
  · have hu : span ℝ (basis κ '' (univ \ {i})) ≤ germ 0 {i} := by
      apply span_le.mpr
      rintro _ ⟨j,⟨_,hj⟩,rfl⟩
      unfold basis raw
      split
      · exact power_germ _ hj _
      · exact trunc_germ_left (knot_inside (by omega)).1 _
    have hx := hu h
    rwa [basis,raw,if_pos hi,iff_false_intro (no_power i)] at hx
  · have ha := knot_inside (show 0 < i-κ by omega)
    have hu : span ℝ (basis κ '' (univ \ {i})) ≤ germ (knot (i-κ)) ∅ := by
      apply span_le.mpr
      rintro _ ⟨j,⟨_,hj⟩,rfl⟩
      unfold basis raw
      split
      · exact power_germ _ (notMem_empty _) _
      · rcases lt_trichotomy (knot (i-κ)) (knot (j-κ)) with ht|he|ht
        · exact trunc_germ_left ht _
        · have := knot_inj (by omega) (by omega) he
          exact (hj (show j = i by omega)).elim
        · exact trunc_germ_right ht
    have hx := hu h
    rw [basis,raw,if_neg hi] at hx
    exact no_knot ha hx

def ortho (κ : ℕ) := gramSchmidtNormed ℝ (basis κ)

theorem orthonormal (κ : ℕ) [NeZero κ] : Orthonormal ℝ (ortho κ) :=
  gramSchmidtNormed_orthonormal (independent _)

def partialSpace (κ n : ℕ) := span ℝ (basis κ '' Iio n)

def spline (κ q : ℕ) := partialSpace κ (κ+2^q)

def rawSpace (κ n : ℕ) := span ℝ (raw κ '' Iio n)

theorem image_raw (κ n : ℕ) : (rawSpace κ n).map rep = partialSpace κ n := by
  rw [rawSpace,Submodule.map_span,image_image]
  rfl

theorem nested_span (κ n : ℕ) : span ℝ (ortho κ '' Iio n) = partialSpace κ n := by
  rw [ortho,span_gramSchmidtNormed,span_gramSchmidt_Iio]
  rfl

theorem continuous_exists (κ i : ℕ) :
    ∃ f ∈ rawSpace κ (i+1), rep f = ortho κ i := by
  change _ ∈ (rawSpace κ (i+1)).map rep
  rw [image_raw,← nested_span]
  exact subset_span ⟨i,Nat.lt_succ_self _,rfl⟩

def ψ (κ i : ℕ) : C(ℝ,ℝ) := (continuous_exists κ i).choose

theorem ψ_mem (κ i : ℕ) : ψ κ i ∈ rawSpace κ (i+1) :=
  (continuous_exists κ i).choose_spec.1

theorem ψ_rep (κ i : ℕ) : rep (ψ κ i) = ortho κ i :=
  (continuous_exists κ i).choose_spec.2

theorem ψ_orth (κ : ℕ) [NeZero κ] : Orthonormal ℝ (fun i => rep (ψ κ i)) := by
  simp_rw [ψ_rep]
  exact orthonormal _

theorem dimension (κ n : ℕ) [NeZero κ] : finrank ℝ (partialSpace κ n) = n := by
  let f := fun i : Fin n => basis κ i
  have he : Set.range f = basis κ '' Iio n := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hi : LinearIndependent ℝ f := (independent _).comp _ Fin.val_injective
  rw [partialSpace,← he,finrank_span_eq_card hi,Fintype.card_fin]

instance (κ n : ℕ) : FiniteDimensional ℝ (partialSpace κ n) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image _)

instance (κ q : ℕ) : FiniteDimensional ℝ (spline κ q) :=
  inferInstanceAs (FiniteDimensional ℝ (partialSpace κ (κ+2^q)))

end AHT.Common.Spline
