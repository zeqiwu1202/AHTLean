import AHT.Common.Support.Poly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Rescale each cell to the unit interval, then compare its L² mass to
the mass on the full support. Endpoints are included in the estimates. -/
noncomputable section
open MeasureTheory Set Module Submodule AHT.Common.Spline
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {κ q j : ℕ}

def cell (q j : ℕ) : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun f := ⟨fun x => f (x / 2^q + grid q j),by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cell_shift {i : ℕ} (hi : i ≤ κ) (a : ℝ) :
    rep (cell q j (shifted i a)) ∈ spline κ 0 := by
  have he : cell q j (shifted i a) =
      ((2:ℝ)^q)⁻¹^i • shifted i (a*2^q - j) := by
    ext x
    change (x / (2:ℝ)^q + grid q j - a)^i = ((2:ℝ)^q)⁻¹^i * (x - (a*2^q - j))^i
    rw [← mul_pow,grid]
    congr 1
    field_simp
    ring
  rw [he,map_smul]
  exact smul_mem _ _ (shifted_mem (fun _ h => spline_of_raw (raw_power (h.trans hi) _)) _)

theorem cell_spline [NeZero κ] (j : ℕ) {f : C(ℝ,ℝ)} (h : f ∈ gridSpace κ q) :
    rep (cell q j f) ∈ spline κ 0 := by
  have hu : gridSpace κ q ≤ (spline κ 0).comap (rep.comp (cell q j)) := by
    apply grid_span
    · intro i hi
      have he : power i = shifted i 0 := by
        ext x; change x^i = (x-0)^i; rw [sub_zero]
      rw [mem_comap,LinearMap.comp_apply,he]
      exact cell_shift hi _
    · intro i _
      rw [mem_comap,LinearMap.comp_apply]
      by_cases ha : i ≤ j
      · have he : rep (cell q j (trunc κ (grid q i))) = rep (cell q j (shifted κ (grid q i))) := by
          apply embed_eq
          intro x hx
          apply trunc_right
          have hh : grid q i ≤ grid q j :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)
          exact hh.trans (le_add_of_nonneg_left (div_nonneg hx.1 (by positivity)))
        rw [he]
        exact cell_shift le_rfl _
      · have he : rep (cell q j (trunc κ (grid q i))) = rep 0 := by
          apply embed_eq
          intro x hx
          apply trunc_left
          rw [grid,grid,← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (add_le_add_left hx.2 _).trans (by
            rw [add_comm]
            exact_mod_cast (show j+1 ≤ i by omega))
        rw [he,map_zero]
        exact zero_mem _
  exact hu h

theorem rep_sq (f : C(ℝ,ℝ)) : ‖rep f‖^2 = ∫ x in (0:ℝ)..1, f x * f x := by
  rw [← real_inner_self_eq_norm_sq,Spline.inner_eq,unitLaw,
    intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

theorem cell_norm (hj : j < 2^q) (f : C(ℝ,ℝ)) :
    ‖rep (cell q j f)‖^2 ≤ 2^q * ‖rep f‖^2 := by
  rw [rep_sq,rep_sq]
  change (∫ x in (0:ℝ)..1, f (x / 2^q + grid q j) * f (x / 2^q + grid q j)) ≤ _
  rw [intervalIntegral.integral_comp_div_add (fun x => f x * f x) (by positivity : (2:ℝ)^q ≠ 0),
    smul_eq_mul,zero_div,zero_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_interval
  · unfold grid; positivity
  · exact le_add_of_nonneg_left (by positivity)
  · rw [grid,← add_div,div_le_one (by positivity),add_comm]
    exact_mod_cast Nat.succ_le_of_lt hj
  · exact .of_forall fun x => mul_self_nonneg _
  exact (f.continuous.mul f.continuous).intervalIntegrable _ _

theorem choose_cell (q : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ j < 2^q, ∃ y ∈ Icc (0:ℝ) 1, y / 2^q + grid q j = x := by
  let c := (2:ℝ)^q
  have hp : 0 < c := by unfold c; positivity
  have hn : 0 < (2:ℕ)^q := by positivity
  let j := min ⌊x*c⌋₊ (2^q-1)
  have h : (j:ℝ) ≤ x*c :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hx.1 hp.le))
  have h' : x*c ≤ (j:ℝ)+1 := by
    unfold j
    rcases min_choice ⌊x*c⌋₊ (2^q-1) with h|h
    · rw [h]; exact (Nat.lt_floor_add_one _).le
    rw [h,← Nat.cast_add_one]
    exact (mul_le_of_le_one_left hp.le hx.2).trans_eq (by
      rw [Nat.sub_add_cancel hn]; simp [c])
  refine ⟨j,by unfold j; omega,x*c-j,⟨sub_nonneg.mpr h,by linarith⟩,?_⟩
  rw [grid,← add_div,sub_add_cancel,mul_div_cancel_right₀ x hp.ne']

end AHT.Common.Support
