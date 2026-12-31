import AHT.Consequences.LogGap

/-! # The powers at infinite null smoothness are genuine limits -/

namespace AHT.Smoothness
noncomputable section

open Filter Topology Real

theorem composite_limit (w : ℝ) :
    Tendsto (fun r : ℝ => -(max r w) / (2*max r w+1)) atTop (𝓝 (-1/2)) := by
  have h := (tendsto_const_nhds (x := (-1:ℝ))).div
    ((tendsto_const_nhds (x := (2:ℝ))).add
      (tendsto_inv_atTop_zero (𝕜 := ℝ))) (by norm_num)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop w,eventually_gt_atTop 0] with r hr hp
  rw [max_eq_left hr]
  rw [Pi.div_apply]
  field_simp

theorem threshold_limit :
    Tendsto (fun r : ℝ => -r / (r+1)) atTop (𝓝 (-1)) := by
  have h := (tendsto_const_nhds (x := (-1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_inv_atTop_zero (𝕜 := ℝ))) (by norm_num)
  rw [add_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hp
  rw [Pi.div_apply]
  field_simp

theorem adaptive_limit (s : Smoothness) (hq : s.q = 0) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun r => rate n r s.w) atTop (𝓝 (s.δ n)) := by
  rw [s.infinite hq]
  have h : (n:ℝ) ≠ 0 := by positivity
  exact (tendsto_const_nhds.max (tendsto_const_nhds.rpow (composite_limit s.w)
    (Or.inl h))).max (tendsto_const_nhds.rpow threshold_limit (Or.inl h))

theorem formula_limit (w : ℝ) {n : ℕ} (hn : 1 < n) :
    Tendsto (fun r => lowerRate r w n) atTop (𝓝 (simpleRate w n)) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have h : (n:ℝ) / log n ≠ 0 := by positivity
  exact (tendsto_const_nhds.max ((tendsto_const_nhds.rpow (composite_limit w)
    (Or.inl h)).mul tendsto_const_nhds)).max
    ((tendsto_const_nhds.rpow threshold_limit (Or.inl h)).mul tendsto_const_nhds)

end
end AHT.Smoothness
