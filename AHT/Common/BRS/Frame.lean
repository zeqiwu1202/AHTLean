import AHT.Common.BRS.Scale
import AHT.Common.Geometry.Bounds

/-! Frames and complete levels for a weight-ordered orthonormal dictionary. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}
open Module Submodule
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Dictionary (κ d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  order : Order κ d
  f : Index d → H
  orth : Orthonormal ℝ f

abbrev Coords (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace Dictionary
variable (D : Dictionary κ d H) {s t : Finset (Index d)}

def space (s : Finset (Index d)) := span ℝ (D.f '' (s : Set (Index d)))

instance (s : Finset (Index d)) : FiniteDimensional ℝ (D.space s) :=
  FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)

theorem dimension (s : Finset (Index d)) : finrank ℝ (D.space s) = #s := by
  have he : Set.range (D.f ∘ (Subtype.val : s → Index d)) = D.f '' (s : Set (Index d)) := by
    ext y
    exact ⟨fun ⟨i,h⟩ => ⟨_,i.property,h⟩, fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  rw [space,← he,finrank_span_eq_card (D.orth.linearIndependent.comp _
    Subtype.val_injective),Fintype.card_coe]

theorem mono (h : s ⊆ t) : D.space s ≤ D.space t :=
  span_mono (Set.image_mono h)

theorem pair_zero (h : Disjoint s t) {x y : H} (hx : x ∈ D.space s) (hy : y ∈ D.space t) :
    ⟪x,y⟫ = 0 := by
  have hst : D.space t ≤ (D.space s)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hsi : D.space s ≤ (ℝ ∙ D.f i)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      apply D.orth.inner_eq_zero
      exact fun he => Finset.disjoint_left.mp h hj (by simpa [he] using hi)
    exact (mem_orthogonal _ _).mpr fun z hz =>
      mem_orthogonal_singleton_iff_inner_left.mp (hsi hz)
  exact (mem_orthogonal _ _).mp (hst hy) _ hx

def col (n : ℕ) (i : Fin n) := D.f (D.order.e i)

theorem orth_col (n : ℕ) : Orthonormal ℝ (D.col n) :=
  D.orth.comp _ (D.order.e.injective.comp Fin.val_injective)

def frame (n : ℕ) : Coords n →ₗᵢ[ℝ] H where
  toFun x := ∑ i, x i • D.col n i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq]
    simpa [← sq,Real.norm_eq_abs,sq_abs] using
      (D.orth_col n).inner_sum (fun i => x i) (fun i => x i) univ

theorem frame_mem (n : ℕ) (y : Coords n) : D.frame n y ∈ D.space (D.order.first n) :=
  by
    change ∑ i : Fin n, y i • D.col n i ∈ _
    refine (D.space _).sum_mem fun i _ => (D.space _).smul_mem _ (subset_span ?_)
    exact ⟨D.order.e i,mem_image_of_mem _ (mem_range.mpr i.isLt),rfl⟩

theorem range_frame (n : ℕ) : Set.range (D.frame n) = (D.space (D.order.first n) : Set H) := by
  have he : LinearMap.range (D.frame n).toLinearMap = D.space (D.order.first n) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact D.frame_mem _ x
    · rw [D.dimension,D.order.card_first,LinearMap.finrank_range_of_inj (D.frame n).injective]
      simp [Coords]
  exact congrArg (fun U : Submodule ℝ H => (U : Set H)) he

abbrev lower (n : ℕ) := D.space (D.order.minus n)
abbrev upper (n : ℕ) := D.space (D.order.plus n)

theorem sub_range (n : ℕ) : (D.lower n : Set H) ⊆ Set.range (D.frame n) := by
  rw [D.range_frame]
  exact D.mono (D.order.sub_first n)

theorem in_upper (n : ℕ) (y : Coords n) : D.frame n y ∈ D.upper n :=
  D.mono (D.order.first_sub n) (D.frame_mem n y)

theorem nested {n m : ℕ} (h : n ≤ m) : Set.range (D.frame n) ⊆ Set.range (D.frame m) := by
  rw [D.range_frame,D.range_frame]
  exact D.mono fun x hx => D.order.mem_first.mpr ((D.order.mem_first.mp hx).trans_le h)

end Dictionary
end AHT.Common.BRS
