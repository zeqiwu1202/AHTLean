import AHT.Size.ChiSquare

/-!
# Deterministic grid and the two uniform chi-square bounds

The upper endpoint and the lower bound on degrees of freedom are the
deterministic inputs from Appendix B.1. The second endpoint is needed only
for anti-concentration. Each slot contains one normalized chi-square law.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace AHT.Size

def scale (n : ℕ) := √(log (log (n : ℝ)))

def shift (n : ℕ) := log (log (n : ℝ)) ^ (-(3 / 4 : ℝ))

theorem logN : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logLogN : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp logN

theorem scale_top : Tendsto scale atTop atTop := tendsto_sqrt_atTop.comp logLogN

theorem shift_small : Tendsto (fun n => shift n * scale n) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp logLogN).congr' ?_
  filter_upwards [logLogN.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, shift, scale, sqrt_eq_rpow, ← rpow_add hn]
  norm_num

/-- Deterministic index endpoints and marginal reference distributions.
Only the slots with i ≤ plus n are used. -/
structure Grid where
  plus : ℕ → ℕ
  minus : ℕ → ℕ
  law : ℕ → ℕ → ChiSquare

namespace Grid

def slots (G : Grid) (n : ℕ) : Finset ℕ := Finset.range (G.plus n + 1)

@[simp] theorem mem_slots {G : Grid} {n i : ℕ} : i ∈ G.slots n ↔ i ≤ G.plus n := by
  simp [slots]

def ratio (G : Grid) (n : ℕ) : ℝ := ((G.plus n : ℝ) + 1) / G.minus n

/-- The growth inputs for B.8. The lower bound is on J, equal to s². -/
structure Growth (G : Grid) : Prop where
  diverges : Tendsto (fun n => (G.plus n : ℝ)) atTop atTop
  upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (G.plus n : ℝ) ≤ C * log (n : ℝ)
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
    c * √(log (n : ℝ)) ≤ (G.law n i).s ^ 2
  lm : ∀ᶠ n in atTop, ∀ i ∈ G.slots n, LaurentMassart (G.law n i)

/-- Additional deterministic buffer assumptions of B.9. -/
structure Buffer (G : Grid) : Prop where
  order : ∀ᶠ n in atTop, G.minus n ≤ G.plus n
  close : Tendsto (fun n => (G.plus n : ℝ) / G.minus n) atTop (𝓝 1)

variable {G : Grid}

theorem lower_diverges (g : Growth G) (b : Buffer G) :
    Tendsto (fun n => (G.minus n : ℝ)) atTop atTop := by
  have h := g.diverges.atTop_mul_pos (by norm_num : (0 : ℝ) < 1⁻¹) (b.close.inv₀ one_ne_zero)
  apply h.congr'
  filter_upwards [g.diverges.eventually (eventually_gt_atTop 0)] with n hn
  rw [inv_div, mul_div_cancel₀ _ hn.ne']

theorem ratio_one (g : Growth G) (b : Buffer G) : Tendsto G.ratio atTop (𝓝 1) := by
  have h := b.close.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (lower_diverges g b))
  simpa only [add_zero, ratio, ← add_div] using h

theorem degrees (g : Growth G) :
    ∀ᶠ n in atTop, ∀ i ∈ G.slots n, scale n ≤ (G.law n i).s := by
  obtain ⟨c, hc, he⟩ := g.lower
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  filter_upwards [he, logN.eventually hl] with n hn hl'
  simp only [Real.norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] at hl'
  intro i hi
  exact sqrt_le_iff.mpr ⟨(G.law n i).spos.le, (le_abs_self _).trans (hl'.trans (hn i hi))⟩

theorem log_level (g : Growth G) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n in atTop, log (1 / (α / G.plus n)) ≤ 2 * scale n ^ 2 := by
  obtain ⟨C, hC, he⟩ := g.upper
  filter_upwards [he, logN.eventually (eventually_gt_atTop 0),
    logLogN.eventually (eventually_ge_atTop 0),
    logLogN.eventually (eventually_ge_atTop (log (C / α))),
    g.diverges.eventually (eventually_gt_atTop 0)] with n hn hn' hl hc hp
  have h : (G.plus n : ℝ) / α ≤ (C / α) * log (n : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hn hα.le
  have hh := log_le_log (div_pos hp hα) h
  rw [log_mul (div_pos hC hα).ne' hn'.ne'] at hh
  rw [scale, sq_sqrt hl, one_div, inv_div]
  linarith

/-- Lemma B.8, uniform over every deterministic grid point. -/
theorem quantile_bound (g : Growth G) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
      (G.law n i).critical (α / G.plus n) ≤ 8 * scale n := by
  filter_upwards [degrees g, log_level g hα, g.lm, scale_top.eventually (eventually_ge_atTop 1),
    g.diverges.eventually (eventually_gt_atTop α)] with n hd hx hm hL hp
  have ha := hα.trans hp
  intro i hi
  exact (G.law n i).upper (hm i hi) (div_pos hα ha)
    ((div_lt_iff₀ ha).mpr (by linarith)) hL (hd i hi) hx

/-- Finite conditions eventually met by the smaller endpoint, for use in
anti-concentration and the random-index comparison. -/
structure Ready (G : Grid) (n : ℕ) (α η : ℝ) : Prop where
  minus_pos : 0 < (G.minus n : ℝ)
  small : α / G.minus n < 1 - exp (-1)
  scale_ge : 6 ≤ scale n
  log_le : log (1 / (α / G.minus n)) ≤ 2 * scale n ^ 2
  width : η ≤ 1 / scale n
  deg : ∀ i ∈ G.slots n, scale n ≤ (G.law n i).s
  lm : ∀ i ∈ G.slots n, LaurentMassart (G.law n i)

theorem ready (g : Growth G) (b : Buffer G) {α : ℝ} (hα : 0 < α)
    {η : ℕ → ℝ} (hη : Tendsto (fun n => η n * scale n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Ready G n α (η n) := by
  have hd := lower_diverges g b
  have hs : 0 < 1 - exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hz := (tendsto_const_nhds (x := α)).div_atTop hd
  filter_upwards [degrees g, log_level g hα, g.lm, scale_top.eventually (eventually_ge_atTop 6),
    b.order, hd.eventually (eventually_gt_atTop 0), hz.eventually (gt_mem_nhds hs),
    hη.eventually (gt_mem_nhds zero_lt_one)] with n hdeg hx hm hL ho hp ha hw
  have hl : 0 < scale n := by linarith
  refine ⟨hp, ha, hL, ?_, (le_div_iff₀ hl).mpr hw.le, hdeg, hm⟩
  rw [one_div, inv_div] at hx ⊢
  have h : (G.minus n : ℝ) ≤ G.plus n := by exact_mod_cast ho
  exact (log_le_log (div_pos hp hα)
    (div_le_div_of_nonneg_right h hα.le)).trans hx


/-- The survival drop over the band centered at the upper quantile. -/
def band (D : ChiSquare) (a η : ℝ) :=
  D.tail (D.critical a - η) - D.tail (D.critical a + η)

def totalBand (G : Grid) (n : ℕ) (α η : ℝ) :=
  ∑ i ∈ G.slots n, band (G.law n i) (α / G.minus n) η

/-- Lemma B.9, the quantitative aggregate bound. -/
theorem band_sum {n : ℕ} {α η : ℝ} (r : Ready G n α η) (hα : 0 < α) (hη : 0 ≤ η) :
    G.totalBand n α η ≤ 2 * exp 20 * α * G.ratio n * (η * scale n) := by
  have ha := div_pos hα r.minus_pos
  have hb : α / G.minus n < 1 := by linarith [r.small, exp_pos (-1)]
  have hL : 1 ≤ scale n := by linarith [r.scale_ge]
  have h (i : ℕ) (hi : i ∈ G.slots n) :
      band (G.law n i) (α / G.minus n) η ≤
        2 * exp 20 * (α / G.minus n) * (η * scale n) := by
    have hl := (G.law n i).lower (r.lm i hi) ha r.small
    have hu := (G.law n i).upper (r.lm i hi) ha hb hL (r.deg i hi) r.log_le
    have hs := (G.law n i).band_bound (r.scale_ge.trans (r.deg i hi)) hL hl hu hη r.width
    rwa [(G.law n i).quantile _ ha hb] at hs
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, slots, Finset.card_range, nsmul_eq_mul, ratio, Nat.cast_add, Nat.cast_one]
  ring

/-- Lemma B.9, the vanishing sum of the chi-square band probabilities. -/
theorem anti_concentration (g : Growth G) (b : Buffer G) {α : ℝ} (hα : 0 < α)
    {η : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto (fun n => η n * scale n) atTop (𝓝 0)) :
    Tendsto (fun n => G.totalBand n α (η n)) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := 2 * exp 20 * α)).mul (ratio_one g b)).mul hη
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hp] with n hn
    unfold totalBand
    refine Finset.sum_nonneg ?_
    intro i _
    exact sub_nonneg.mpr ((G.law n i).antitone (by linarith))
  · filter_upwards [hp, ready g b hα hη] with n hn hr
    exact band_sum hr hα hn

end Grid
end AHT.Size
