import AHT.Common.Spline.Products
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-! The polynomial norm comparison on the unit interval follows from
finite dimensionality and uniqueness of continuous L² representatives. -/
noncomputable section
open MeasureTheory Set Module Submodule AHT.Common.Spline
namespace AHT.Common.Support

variable {κ q j : ℕ}

theorem representatives_exist (p : spline κ 0) :
    ∃ f : C(ℝ,ℝ), rep f = p := by
  have h : (p : UnitSpace) ∈ spline κ 0 := p.property
  change (p : UnitSpace) ∈ partialSpace κ (κ+2^0) at h
  rw [← image_raw] at h
  obtain ⟨f,_,he⟩ := h
  exact ⟨f,he⟩

def representative (p : spline κ 0) := (representatives_exist p).choose

theorem representative_rep (p : spline κ 0) : rep (representative p) = p :=
  (representatives_exist p).choose_spec

def polynomial (κ : ℕ) : spline κ 0 →ₗ[ℝ] C(Icc (0:ℝ) 1,ℝ) where
  toFun p := (representative p).restrict _
  map_add' p q := by
    have he : rep (representative (p+q)) = rep (representative p + representative q) := by
      rw [map_add,representative_rep,representative_rep,representative_rep]; rfl
    ext x
    exact rep_agree he x.property
  map_smul' c p := by
    have he : rep (representative (c • p)) = rep (c • representative p) := by
      rw [map_smul,representative_rep,representative_rep]; rfl
    ext x
    exact rep_agree he x.property

theorem unit_bound (κ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : C(ℝ,ℝ)), rep g ∈ spline κ 0 → ∀ x ∈ Icc (0:ℝ) 1, g x ^ 2 ≤ C * ‖rep g‖^2 := by
  haveI : FiniteDimensional ℝ (spline κ 0) :=
    FiniteDimensional.span_of_finite _ ((finite_Iio _).image _)
  let T := (polynomial κ).toContinuousLinearMap
  refine ⟨‖T‖^2,sq_nonneg _,?_⟩
  intro g hg x hx
  let p : spline κ 0 := ⟨rep g,hg⟩
  have he : (T p) ⟨x,hx⟩ = g x := rep_agree (show rep (representative p) = rep g from
    representative_rep p) hx
  have h := ((T p).norm_coe_le_norm ⟨x,hx⟩).trans (T.le_opNorm p)
  rw [he,Real.norm_eq_abs] at h
  rw [← mul_pow]
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

end AHT.Common.Support
