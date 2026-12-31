import AHT.Power.CanonicalMargins

/-! Dyadic rounding for the two terminal widths of B.16. -/
namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology Blocks Classical

variable {P : Parameters} {J L : ℕ → ℕ} {a : ℝ}

def Rounded (L : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∀ᶠ n in atTop, eta (L n) ≤ w n ∧ w n < 2*eta (L n)

theorem rounded {w : ℕ → ℝ} (ha : 0 < a) (hw : ∀ᶠ n in atTop, 0 < w n)
    (hu : Growth P.R (-a) w) (hl : Growth P.R a (fun n => (w n)⁻¹)) :
    ∃ L, Terminal P a L ∧ Rounded L w := by
  have he : ∀ᶠ n in atTop, ∃ i, eta i ≤ w n ∧ w n < 2 * eta i := by
    filter_upwards [hw,(hu.vanish (by linarith)).eventually_lt_const zero_lt_one] with n h h'
    exact dyadic_scale h h'.le
  let L (n : ℕ) := if h : ∃ i, eta i ≤ w n ∧ w n < 2*eta i then h.choose else 0
  have hL : Rounded L w := by
    filter_upwards [he] with n hn
    unfold L
    rw [dif_pos hn]
    exact hn.choose_spec
  refine ⟨L,⟨hu.mono ?_,(hl.scale 2).mono ?_⟩,hL⟩
  · filter_upwards [hL] with n hn
    rw [abs_of_pos (eta_pos _)]
    exact hn.1.trans (le_abs_self _)
  · filter_upwards [hL,hw] with n hn hp
    rw [abs_of_pos (inv_pos.mpr (eta_pos _)),abs_of_pos (by positivity),
      ← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ (eta_pos _)]
    linarith [hn.2]

theorem log_large : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem inv_log (P : Parameters) : Growth P.R 0 (fun n : ℕ => (log n)⁻¹) := by
  refine (Growth.fixed _ 1).mono ?_
  filter_upwards [log_large.eventually_ge_atTop 1] with n hn
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hn)), abs_one]
  exact inv_le_one_of_one_le₀ hn

def roughWidth (P : Parameters) (J : ℕ → ℕ) (n : ℕ) :=
  (P.value J n / √(J n) / log n)^2

def smoothWidth (P : Parameters) (J : ℕ → ℕ) (n : ℕ) :=
  P.value J n / √n / log n

namespace grid
variable (hj : P.grid J)
include hj

theorem target_upper : Growth P.R (P.d-P.v/2) (P.value J) :=
  (((Growth.sample _).mul P.δ_upper.sq).divide hj.lower.inv_root).weaken
    (by change 2+P.d+(-1 + -1)+ -P.v/2 ≤ _; linarith)

theorem paper_rough (hq : 1 ≤ P.q) :
    ∃ L, Terminal P P.rough L ∧ Rounded L (P.roughWidth J) := by
  have hd : P.d = P.q := max_eq_left (by linarith [P.hv])
  refine rounded P.rough_pos ?_ ?_ ?_
  · filter_upwards [hj.target_large.eventually_gt_atTop 0,hj.pos,log_large.eventually_gt_atTop 0]
      with n hv hJ hl
    have hj' : 0 < J n := hJ
    unfold roughWidth; positivity
  · exact (((hj.target_upper.divide hj.lower.inv_root).divide P.inv_log).sq).weaken
      (by unfold rough; linarith)
  · refine (((P.log_n.mul (hj.upper.root.mul hj.target_inverse)).sq).weaken
      (by unfold rough; linarith : _ ≤ P.rough)).eq ?_
    filter_upwards with n
    rw [roughWidth,← inv_pow,inv_div,div_eq_mul_inv,inv_div,div_eq_mul_inv]

theorem paper_smooth (hq : P.q < 1) :
    ∃ L, Terminal P P.smooth L ∧ Rounded L (P.smoothWidth J) := by
  have hb : P.R.b = 2+P.d := rfl
  refine rounded (P.smooth_choice hq).positive ?_ ?_ ?_
  · filter_upwards [hj.target_large.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
      log_large.eventually_gt_atTop 0] with n hv hn hl
    unfold smoothWidth; positivity
  · exact ((hj.target_upper.divide (Growth.inv_sample _).inv_root).divide P.inv_log).weaken
      (by unfold smooth; linarith)
  · refine ((P.log_n.mul ((Growth.sample _).root.mul hj.target_inverse)).weaken
      (by unfold smooth; linarith : _ ≤ P.smooth)).eq ?_
    filter_upwards with n
    rw [smoothWidth,inv_div,div_eq_mul_inv,inv_div,div_eq_mul_inv]

theorem dim_small : ∀ᶠ n in atTop, (J n:ℝ)^2 ≤ n :=
  hj.upper.sq.eventually_le (Growth.inv_sample _) (by linarith [P.twice_dim])
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0)

theorem dim_log : ∀ᶠ n : ℕ in atTop, 4*log n ≤ √(J n) := by
  apply (P.log_n.scale 4).eventually_le hj.lower.inv_root (by linarith [P.vpos])
  filter_upwards [hj.pos] with n h
  exact sqrt_pos.mpr (by exact_mod_cast (show 0 < J n from h))

end grid
end
end AHT.Power.Parameters
