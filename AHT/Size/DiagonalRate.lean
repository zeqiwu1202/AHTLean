import AHT.Size.Comparison

/-! # Uniform rates for the diagonal correction in Lemma B.11 -/

open Real Filter
open scoped Topology
noncomputable section
namespace AHT.Size.DiagonalRate

theorem small_power {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, log (log (n : ℝ)) ≤ (log (n : ℝ)) ^ r := by
  have hl := (isLittleO_log_rpow_atTop hr).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [logN.eventually hl, logN.eventually (eventually_ge_atTop 0)] with n hn hp
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hp r)] at hn
  exact (le_abs_self _).trans hn

theorem empirical {n s : ℝ} (hn : 0 < n) (hs : s ^ 2 ≤ √n) :
    s * n ^ (-(3 / 7 : ℝ)) ≤ n ^ (-(5 / 28 : ℝ)) := by
  have hu : s ≤ √(√n) := by nlinarith [sq_sqrt (sqrt_nonneg n), sqrt_nonneg (√n)]
  refine (mul_le_mul_of_nonneg_right hu (by positivity :
    0 ≤ n ^ (-(3 / 7 : ℝ)))).trans (le_of_eq ?_)
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hn.le, ← rpow_add hn]
  norm_num

theorem bias {c x s w : ℝ} (hc : 0 < c) (hx : 0 < x) (hs : 0 < s) (hw : 1 / 2 < w)
    (hl : c * √x ≤ s ^ 2) :
    s * (s ^ 2) ^ (-w) ≤ c ^ (1 / 2 - w) / x ^ ((w - 1 / 2) / 2) := by
  have he : s * (s ^ 2) ^ (-w) = (s ^ 2) ^ (1 / 2 - w) := by
    rw [sub_eq_add_neg, rpow_add (by positivity : 0 < s ^ 2), ← sqrt_eq_rpow, sqrt_sq hs.le]
  rw [he]
  refine (rpow_le_rpow_of_nonpos (by positivity) hl (by linarith :
    1 / 2 - w ≤ 0)).trans (le_of_eq ?_)
  rw [mul_rpow hc.le (sqrt_nonneg _), ← rpow_div_two_eq_sqrt _ hx.le,
    show (1 / 2 - w) / 2 = -((w - 1 / 2) / 2) by ring, rpow_neg hx.le, ← div_eq_mul_inv]

def expression (n : ℕ) (s w d : ℝ) :=
  s * ((n : ℝ) ^ (-(3 / 7 : ℝ)) + s / √(n : ℝ) + (s ^ 2) ^ (-w) + d)

/-- The two operator-controlled terms and the two powers are uniform in J.
The sample size need not be fixed in advance. -/
theorem uniform {G : Grid} (g : G.Growth) {A C w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hw : 1 / 2 < w) {d : ℕ → ℕ → ℝ}
    (h : ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
      (G.law n i).s ^ 2 / √(n : ℝ) ≤ A / log (log (n : ℝ)) ∧
      (G.law n i).s * d n i ≤ A / log (log (n : ℝ)))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
      C * expression n (G.law n i).s w (d n i) ≤ Comparison.quarter n δ := by
  obtain ⟨c, hc, he⟩ := g.lower
  let B := 1 + 2 * A + c ^ (1 / 2 - w)
  have ht := Comparison.transfer_rate hd (C * B)
  filter_upwards [he, h, small_power (by norm_num : (0 : ℝ) < 5 / 28),
    small_power (by linarith : 0 < (w - 1 / 2) / 2), logLogN.eventually (eventually_gt_atTop A),
    logN.eventually (eventually_gt_atTop 0), tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (0 : ℝ)), Comparison.quarter_pos hd, ht.eventually (gt_mem_nhds zero_lt_one)]
    with n hl hop h1 h2 hll hln hn hδ hu
  have hp := hA.trans_lt hll
  have h3 := (div_lt_iff₀ (mul_pos hδ hp)).mp hu
  have h4 : C * (B / log (log (n : ℝ))) ≤ Comparison.quarter n δ := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  intro i hi
  have hs := (G.law n i).spos
  have hd1 := (hop i hi).1
  have hd2 := (hop i hi).2
  have hs' : (G.law n i).s ^ 2 ≤ √(n : ℝ) :=
    (div_le_one (by positivity : 0 < √(n : ℝ))).mp
      (hd1.trans ((div_le_one hp).mpr hll.le))
  have h5 : log (log (n : ℝ)) ≤ (n : ℝ) ^ (5 / 28 : ℝ) :=
    h1.trans (rpow_le_rpow hln.le (log_le_self hn.le) (by norm_num))
  have h6 := empirical hn hs'
  rw [rpow_neg hn.le (5 / 28 : ℝ), ← one_div] at h6
  have h7 := h6.trans (div_le_div_of_nonneg_left zero_le_one hp h5)
  have h8 := (bias hc hln hs hw (hl i hi)).trans (div_le_div_of_nonneg_left
    (by positivity) hp h2)
  apply le_trans _ h4
  apply mul_le_mul_of_nonneg_left _ hC
  unfold B expression
  rw [mul_add, mul_add, mul_add, ← mul_div_assoc, ← sq, add_div, add_div, mul_div_assoc 2]
  linarith only [hd1, hd2, h7, h8]


structure Bounds {E : ℕ → Experiment} (G : Grid) (W : ∀ n, Comparison.Split (E n)) : Prop where
  control : ∃ (A C w : ℝ) (d : ℕ → ℕ → ℝ), 0 ≤ A ∧ 0 ≤ C ∧ 1 / 2 < w ∧
    (∀ᶠ n in atTop, ∀ i ∈ G.slots n,
      (G.law n i).s ^ 2 / √(n : ℝ) ≤ A / log (log (n : ℝ)) ∧
      (G.law n i).s * d n i ≤ A / log (log (n : ℝ))) ∧
    (∀ᶠ n in atTop, ∀ i ∈ G.slots n, ∀ ω ∉ (W n).exceptional,
      (W n).diagonal i ω ≤ C * expression n (G.law n i).s w (d n i))

theorem restricted_fit {E : ℕ → Experiment} {G : Grid} {W : ∀ n, Comparison.Split (E n)}
    {A B q : ℝ} (g : G.Growth) (h : Comparison.Bounds G W A B q) (b : Bounds G W)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (E n).P.real ((E n).excess G n (δ * shift n))) atTop (𝓝 0) := by
  obtain ⟨a, c, w, d, ha, hc, hw, ho, hb⟩ := b.control
  apply Comparison.comparison g h hd
  · filter_upwards [hb, uniform g ha hc hw ho hd] with n hb' hu
    intro i hi ω hω
    exact (hb' i hi ω hω).trans (hu i hi)

end AHT.Size.DiagonalRate

namespace AHT.Size

/-- Upstream conditions with the two asymptotic probability comparisons
replaced by finite conditional bounds and geometric grid assumptions. -/
structure Conditions (E : ℕ → Experiment) (G : Grid) : Prop where
  growth : G.Growth
  buffer : G.Buffer
  localized : Tendsto (fun n => (E n).P.real ((E n).outside G n)) atTop (𝓝 0)
  oracleLaw : ∀ᶠ n in atTop, (E n).coupled G n
  split : ∃ (W : ∀ n, Comparison.Split (E n)) (A B q : ℝ),
    Comparison.Bounds G W A B q ∧ DiagonalRate.Bounds G W
  marginal : ∃ (N : Marginal.Normal) (B C : ℝ), Marginal.Data E G N B C

theorem Conditions.toInputs {E : ℕ → Experiment} {G : Grid} (h : Conditions E G) :
    Inputs E G := by
  obtain ⟨W, A, B, q, hw, hd⟩ := h.split
  obtain ⟨N, b, c, hm⟩ := h.marginal
  refine ⟨h.growth, h.buffer, h.localized, h.oracleLaw, ?_, Marginal.approximation h.growth hm⟩
  simpa only [one_mul] using DiagonalRate.restricted_fit h.growth hw hd zero_lt_one

/-- Size control through the explicit finite-error lemmas, including the
uniform order of the supremum and limsup. -/
theorem size_from_finite_bounds {ι : Type*} [Nonempty ι] (E : ℕ → ι → Experiment) (G : ι → Grid)
    (h : ∀ p : ℕ → ι, Conditions (fun n => E n (p n)) (along G p))
    {α : ℝ} (hα : 0 < α) :
    limsup (fun n => ⨆ p, (E n p).rejectionProb (G p) n α) atTop ≤ α :=
  size_uniform E G (fun p => (h p).toInputs) hα

end AHT.Size
