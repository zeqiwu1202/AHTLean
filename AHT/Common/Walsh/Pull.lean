import AHT.Common.Walsh.Axis

/-! Pulling a continuous spline back by the affine chart of a dyadic cell. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}

def pullAxis (a : Fin (2^q)) : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun f := ⟨fun x => f ((a.val+x)/(2:ℝ)^q),by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_power (a : Fin (2^q)) (m : ℕ) :
    pullAxis a (power m) = ((2:ℝ)^q)⁻¹ ^m • shifted m (-a.val) := by
  ext x
  change ((a.val+x)/(2:ℝ)^q)^m = _ * (x- -a.val)^m
  rw [← mul_pow,sub_neg_eq_add,add_comm x,div_eq_inv_mul]

theorem pull_trunc (a : Fin (2^q)) (κ j k : ℕ) :
    pullAxis a (trunc κ (grid (q+j) k)) =
      ((2:ℝ)^q)⁻¹ ^κ • trunc κ (grid j k-a.val) := by
  ext x
  change max ((a.val+x)/(2:ℝ)^q-grid (q+j) k) 0 ^κ =
    _ * max (x-(grid j k-a.val)) 0 ^κ
  rw [← mul_pow,mul_max_of_nonneg _ _ (by positivity),mul_zero,grid,grid,pow_add]
  congr 2
  field_simp
  ring

variable [NeZero κ]

omit [NeZero κ] in
theorem shifted_grid (hi : m ≤ κ) (j : ℕ) (x : ℝ) :
    rep (shifted m x) ∈ spline κ j :=
  shifted_mem (fun _ hk => spline_of_raw (raw_power (hk.trans hi) _)) _

theorem knot_piece (a : Fin (2^q)) (j k : ℕ) :
    rep (trunc κ (grid j k-a.val)) ∈ spline κ j := by
  by_cases h : k ≤ a.val * 2^j
  · have hh : grid j k - a.val ≤ 0 := by
      rw [sub_nonpos,grid,div_le_iff₀ (by positivity)]
      exact_mod_cast h
    have he : rep (trunc κ (grid j k-a.val)) = rep (shifted κ (grid j k-a.val)) :=
      embed_eq _ _ _ (fun x hx => trunc_right (hh.trans hx.1))
    rw [he]
    exact shifted_grid le_rfl _ _
  · have he : grid j k-a.val = grid j (k-a.val*2^j) := by
      rw [grid,grid,Nat.cast_sub (le_of_not_ge h),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    rw [he]
    by_cases hl : k-a.val*2^j < 2^j
    · exact spline_of_raw (raw_grid _ ⟨by omega,hl⟩)
    · have ha : 1 ≤ grid j (k-a.val*2^j) := by
        rw [grid,one_le_div (by positivity)]
        exact_mod_cast le_of_not_gt hl
      have hz : rep (trunc κ (grid j (k-a.val*2^j))) = rep 0 :=
        embed_eq _ _ _ (fun x hx => trunc_left (hx.2.trans ha))
      rw [hz,map_zero]
      exact zero_mem _

theorem pull_grid (a : Fin (2^q)) {f : C(ℝ,ℝ)} (hf : f ∈ gridSpace κ (q+j)) :
    rep (pullAxis a f) ∈ spline κ j := by
  have h : gridSpace κ (q+j) ≤ (spline κ j).comap (rep.comp (pullAxis a)) := by
    apply grid_span
    · intro i hi
      rw [mem_comap,LinearMap.comp_apply,pull_power,map_smul]
      exact smul_mem _ _ (shifted_grid hi _ _)
    · intro i _
      rw [mem_comap,LinearMap.comp_apply,pull_trunc,map_smul]
      exact smul_mem _ _ (knot_piece _ _ _)
  exact h hf

theorem pull_brs (a : Fin (2^q)) (h : ∀ k, cost κ q k ≤ weight κ m → k-κ < 2^L) :
    rep (pullAxis a (ψ κ m)) ∈ axisSpace κ L (weight κ m) q := by
  apply axis_contains (fits_depth h)
  apply pull_grid
  have hs : m-κ < 2^(q+(depthOf κ m-q)) :=
    (depth_covers κ m).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact (show rawSpace κ (m+1) ≤ gridSpace κ (q+(depthOf κ m-q)) from
    span_mono (image_mono (Iio_subset_Iio (by omega)))) (ψ_mem κ m)

end AHT.Common.Pairing.Walsh
