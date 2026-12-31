import AHT.Size.Leverage

/-! # Restricted coefficient, projection bridge and the full diagonal bound -/

open MeasureTheory Real
noncomputable section
namespace AHT.Size.Row

variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}
  {r : Row H X W Z n} {g : Grid} {i : ℕ} {B C E c w w₀ : ℝ} {ω : Space Z n}

def rate (n : ℕ) (s : ℝ) := (n : ℝ) ^ (-(3/7 : ℝ)) + s / √(n : ℝ)

def remainder (n : ℕ) (s w d : ℝ) := rate n s + (s ^ 2) ^ (-w) + d

def mu (r : Row H X W Z n) (i : ℕ) (h : H) := coefficient r.D r.P (r.slot i).z h

def muHat (r : Row H X W Z n) (i : ℕ) (ω : Space Z n) (h : H) :=
  Transfer.avg (fun k => observed r.D (r.slot i).z h k ω)

theorem objective_eq (r : Row H X W Z n) (i : ℕ) (ω : Space Z n) (h : H) :
    r.objective i h ω = ‖(r.slot i).B ω (r.muHat i ω h)‖ ^ 2 := by
  simp only [objective, inputs, muHat, Transfer.avg, map_smul, map_sum]

/-- The two empirical inequalities are needed only at the comparator
and at the fit. The respective weights are the whitened basis and the
squared norm of its population projection. -/
structure Errors (r : Row H X W Z n) (g : Grid) (i : ℕ) (ω : Space Z n) (E c w : ℝ) : Prop where
  vector : ∀ h, h = r.hₙ ∨ h = (r.slot i).fit ω →
    ‖r.mu i h - r.muHat i ω h‖ ≤ E * rate n (g.law n i).s
  scalar : ∀ h, h = r.hₙ ∨ h = (r.slot i).fit ω →
    |r.empWeighted i h ω - r.weighted i h| ≤ E * rate n (g.law n i).s * (g.law n i).s ^ 2
  bridge : c * ‖r.D.moment r.P ((r.slot i).fit ω)‖ ≤
    ‖(r.slot i).A (r.mu i ((r.slot i).fit ω))‖ + E * ((g.law n i).s ^ 2) ^ (-w)

def fitFactor (C E c : ℝ) := 2 * (2 * (C + 2 * E) + C + E) / c

def diagonalFactor (B C E c : ℝ) := E + B * C + (E + B * fitFactor C E c) + B

namespace Valid

theorem rate_le (a : r.Valid g i B C) (w : ℝ) :
    rate n (g.law n i).s ≤ remainder n (g.law n i).s w (r.slot i).d := by
  unfold remainder
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) a.d

theorem cmp_rate (a : r.Valid g i B C) (hs : 1 ≤ (g.law n i).s) (hc : 0 ≤ C) :
    ‖r.D.moment r.P r.hₙ‖ ≤ C * rate n (g.law n i).s := by
  rw [rate, mul_add, ← mul_div_assoc]
  refine a.approx.trans (le_add_of_nonneg_of_le (by positivity) ?_)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hc hs) (sqrt_nonneg _)

theorem fitted_projection (a : r.Valid g i B C) (hs : 1 ≤ (g.law n i).s) (hC : 0 ≤ C)
    (err : r.Errors g i ω E c w)
    (hω : ω ∉ r.exceptional) (hu : (r.slot i).d ≤ 1)
    (hal : ‖(r.slot i).B ω - (r.slot i).A‖ ≤ (r.slot i).d) :
    ‖(r.slot i).B ω (r.mu i ((r.slot i).fit ω))‖ ≤
      (2 * (C + 2*E) + C) * rate n (g.law n i).s := by
  let v := r.slot i
  let s := (g.law n i).s
  have hb : ‖v.B ω‖ ≤ 2 := by
    have ha : ‖v.A‖ ≤ 1 := Projected.opNorm_le _ a.rows
    have hd' : ‖v.B ω - v.A‖ ≤ 1 := hal.trans hu
    linarith [norm_sub_norm_le (v.B ω) v.A]
  have hx := err.vector (v.fit ω) (Or.inr rfl)
  have hy : ‖r.muHat i ω r.hₙ - r.mu i r.hₙ‖ ≤ E * rate n s := by
    rw [norm_sub_rev]
    exact err.vector _ (Or.inl rfl)
  have hfit := a.fit ω hω
  rw [objective_eq, objective_eq] at hfit
  have hfun := Restricted.restricted_slack hb hx hy hC hfit
  have hslack : C / √(n:ℝ) ≤ C * rate n s := by
    rw [rate, mul_add, ← mul_div_assoc]
    exact le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hC hs) (sqrt_nonneg _))
  have hcomp := (a.whitened.bessel _).trans (a.cmp_rate hs hC)
  change ‖v.B ω (r.mu i (v.fit ω))‖ ≤ (2 * (C + 2*E) + C) * rate n s
  refine hfun.trans ?_
  change 2 * (‖r.mu i r.hₙ‖ + 2 * (E * rate n s)) + C / √(n:ℝ) ≤ _
  change ‖r.mu i r.hₙ‖ ≤ C * rate n s at hcomp
  linarith only [hcomp,hslack]

theorem fitted (a : r.Valid g i B C) (hs : 1 ≤ (g.law n i).s) (hC : 0 ≤ C)
    (he : 0 ≤ E) (hc : 0 < c) (err : r.Errors g i ω E c w)
    (hω : ω ∉ r.exceptional) (hu : (r.slot i).d ≤ 1) (hd : (r.slot i).d ≤ c/2)
    (hal : ‖(r.slot i).B ω - (r.slot i).A‖ ≤ (r.slot i).d) :
    ‖r.D.moment r.P ((r.slot i).fit ω)‖ ≤ fitFactor C E c *
      (rate n (g.law n i).s + ((g.law n i).s ^ 2) ^ (-w)) := by
  let v := r.slot i
  let s := (g.law n i).s
  have hproj := a.fitted_projection hs hC err hω hu hal
  change ‖v.B ω (r.mu i (v.fit ω))‖ ≤ (2 * (C + 2*E) + C) * rate n s at hproj
  have hx' : ‖r.mu i (v.fit ω)‖ ≤ ‖r.D.moment r.P (v.fit ω)‖ := a.whitened.bessel _
  rw [norm_sub_rev] at hal
  refine (Restricted.absorb_bridge hc hd hal hx' err.bridge).trans ?_
  change 2 * (‖v.B ω (r.mu i (v.fit ω))‖ + E * (s ^ 2) ^ (-w)) / c ≤
    fitFactor C E c * (rate n s + (s ^ 2) ^ (-w))
  rw [fitFactor, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  have hr : 0 ≤ rate n s := by unfold rate; positivity
  linarith only [hproj, mul_nonneg he hr,
    mul_nonneg (by positivity : 0 ≤ 2 * (C + 2 * E) + C) (by positivity : 0 ≤ (s ^ 2) ^ (-w))]

theorem weighted_bound (a : r.Valid g i B C) (err : r.Errors g i ω E c w)
    (he : 0 ≤ E) {h : H} (hh : h = r.hₙ ∨ h = (r.slot i).fit ω)
    {A : ℝ} (hm : ‖r.D.moment r.P h‖ ≤ A * remainder n (g.law n i).s w (r.slot i).d) :
    |r.empWeighted i h ω| ≤ (E + B * A) * remainder n (g.law n i).s w (r.slot i).d *
      (g.law n i).s ^ 2 := by
  have hx := mul_le_mul_of_nonneg_left hm ((sq_nonneg _).trans a.envelope)
  have hy := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.rate_le w) he)
    (sq_nonneg (g.law n i).s)
  linarith only [hy, hx, a.population h, err.scalar h hh,
    abs_sub_abs_le_abs_sub (r.empWeighted i h ω) (r.weighted i h)]

theorem full_diagonal (a : r.Valid g i B C) (hn : 0 < n) (hs : 1 ≤ (g.law n i).s)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (he : 0 ≤ E) (hc : 0 < c) (hw : 0 < w₀)
    (ht : w₀ ≤ weight r.D.τ) (err : r.Errors g i ω E c w)
    (hω : ω ∉ r.exceptional) (hu : (r.slot i).d ≤ 1) (hd : (r.slot i).d ≤ c/2)
    (hal : ‖(r.slot i).B ω - (r.slot i).A‖ ≤ (r.slot i).d)
    (hg : ω ∈ (r.split g C).good i) :
    (r.split g C).diagonal i ω ≤ diagonalFactor B C E c / w₀ *
      DiagonalRate.expression n (g.law n i).s w (r.slot i).d := by
  have hf := (a.fitted hs hC he hc err hω hu hd hal).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a.d)
      (by unfold fitFactor; positivity))
  have hx := a.weighted_bound err he (Or.inr rfl) hf
  have hy := a.weighted_bound err he (Or.inl rfl) ((a.cmp_rate hs hC).trans
    (mul_le_mul_of_nonneg_left (a.rate_le w) hC))
  let s := (g.law n i).s
  let u := remainder n s w (r.slot i).d
  have hs' : 0 < s := (g.law n i).spos
  have hd' : (r.slot i).d ≤ u := le_add_of_nonneg_left (by unfold rate; positivity)
  have hu' : 0 ≤ u := a.d.trans hd'
  have hf : 0 ≤ diagonalFactor B C E c := by unfold diagonalFactor fitFactor; positivity
  refine (a.diagonal hn ω hg).trans ?_
  have hi : 0 ≤ (r.slot i).d := a.d
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hw hs')
    (mul_le_mul_of_nonneg_right ht hs'.le)).trans ?_
  calc
    _ ≤ (diagonalFactor B C E c * u * s ^ 2) / (w₀ * s) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      change |r.empWeighted i r.hₙ ω| ≤ (E + B * C) * u * s ^ 2 at hy
      change |r.empWeighted i ((r.slot i).fit ω) ω| ≤ (E + B * fitFactor C E c) * u * s ^ 2 at hx
      unfold diagonalFactor
      linarith only [hy, hx, mul_le_mul_of_nonneg_right hd' (show 0 ≤ B * s^2 by positivity)]
    _ = diagonalFactor B C E c / w₀ * (s * u) := by field_simp

end Valid
end AHT.Size.Row
