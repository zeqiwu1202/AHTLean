import AHT.Common.Spline.Coarse
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Change of scale at the origin, including the inverse change for all
coarse-grid tests. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule

def scale (a : ℝ) : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun f := ⟨fun x => f (a*x),by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scale_power (a : ℝ) (i : ℕ) : scale a (power i) = a^i • power i := by
  ext x
  exact mul_pow a x i

theorem scale_trunc {a : ℝ} (ha : 0 < a) (κ : ℕ) (b : ℝ) :
    scale a (trunc κ b) = a^κ • trunc κ (b/a) := by
  ext x
  change max (a*x-b) 0 ^ κ = a^κ * max (x-b/a) 0 ^ κ
  rw [← mul_pow,mul_max_of_nonneg _ _ ha.le,mul_zero,mul_sub,mul_div_cancel₀ _ ha.ne']

theorem scale_up (q : ℕ) {f : C(ℝ,ℝ)} (h : f ∈ gridSpace κ j) :
    scale (2^q) f ∈ gridSpace κ (q+j) := by
  have hu : gridSpace κ j ≤ (gridSpace κ (q+j)).comap (scale (2^q)) := by
    apply grid_span
    · intro i hi
      rw [mem_comap,scale_power]
      exact smul_mem _ _ (raw_power hi _)
    · intro i hi
      rw [mem_comap,scale_trunc (by positivity)]
      have he : grid j i / (2:ℝ)^q = grid (q+j) i := by
        rw [grid,grid,pow_add]
        field_simp
      rw [he]
      exact smul_mem _ _ (raw_grid _ ⟨hi.1,hi.2.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))⟩)
  exact hu h

theorem scale_down [NeZero κ] (q : ℕ) {f : C(ℝ,ℝ)} (h : f ∈ gridSpace κ (q+j)) :
    rep (scale ((2^q)⁻¹) f) ∈ spline κ j := by
  have hu : gridSpace κ (q+j) ≤ (spline κ j).comap (rep.comp (scale ((2^q)⁻¹))) := by
    apply grid_span
    · intro i hi
      rw [mem_comap,LinearMap.comp_apply,scale_power,map_smul]
      exact smul_mem _ _ (spline_of_raw (raw_power hi _))
    · intro i hi
      rw [mem_comap,LinearMap.comp_apply,scale_trunc (by positivity)]
      have he : grid (q+j) i / ((2:ℝ)^q)⁻¹ = grid j i := by
        rw [grid,grid,pow_add]
        field_simp
      rw [he,map_smul]
      apply smul_mem
      by_cases hj : i < 2^j
      · exact spline_of_raw (raw_grid _ ⟨hi.1,hj⟩)
      · have hz : rep (trunc κ (grid j i)) = rep 0 := by
          have ha : 1 ≤ grid j i := by
            rw [grid,one_le_div (by positivity)]
            exact_mod_cast le_of_not_gt hj
          exact embed_eq _ _ _ (fun x hx => trunc_left (hx.2.trans ha))
        rw [hz,map_zero]
        exact zero_mem _
  exact hu h

end AHT.Common.Spline
