import AHT.Size.Moments
import AHT.Size.Rejection
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Kolmogorov approximation and dyadic summation in Lemma B.12 -/

open Filter MeasureTheory Real Finset
open scoped Topology
noncomputable section

namespace AHT.Size.Marginal

/-- Only the differential equation for the normal CDF and the upper bound
on the Gaussian prefactor enter the scale comparison. -/
structure Normal where
  cdf : ℝ → ℝ
  k : ℝ
  hk : k ∈ Set.Icc (0 : ℝ) 1
  deriv : ∀ u : ℝ, HasDerivAt cdf (k * exp (-(u ^ 2 / 2))) u

theorem Normal.score (N : Normal) (u : ℝ) :
    |u * (N.k * exp (-(u ^ 2 / 2)))| ≤ 1 := by
  have he : |u| ≤ exp (u ^ 2 / 2) := by
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  rw [abs_mul, abs_mul, abs_of_nonneg N.hk.1, abs_of_pos (exp_pos _), exp_neg,
    ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) N.hk.2).trans he

theorem Normal.scale_lipschitz (N : Normal) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (t : ℝ) : |N.cdf (t / a) - N.cdf (t / b)| ≤ b - a := by
  let f (x : ℝ) := N.cdf (t / x)
  let g (x : ℝ) := -((t / x) * (N.k * exp (-((t / x) ^ 2 / 2)))) / x
  let I := Set.Icc a b
  have hp (x : ℝ) (hx : x ∈ I) : 0 < x := zero_lt_one.trans_le (ha.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt f (g x) I x := by
    have h := hp x hx
    have hu := (hasDerivAt_const x t).div (hasDerivAt_id' x) h.ne'
    have hv := (N.deriv (t / x)).comp x hu
    apply HasDerivAt.hasDerivWithinAt
    convert hv using 1
    unfold g
    field_simp
    ring
  have hg (x : ℝ) (hx : x ∈ I) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (hp x hx)]
    exact (div_le_self (abs_nonneg _) (ha.trans hx.1)).trans (N.score _)
  have hv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hg (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hv
  exact hv

def variance (n : ℕ) := 2 * ((n : ℝ) - 1) / n

theorem Normal.rescale (N : Normal) {n : ℕ} (hn : 4 ≤ n) (t : ℝ) :
    |N.cdf (t / √(variance n)) - N.cdf (t / √2)| ≤ 2 / (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hv : 1 ≤ variance n := Moments.variance_ge (by linarith : (2 : ℝ) ≤ n)
  have he : 2 - variance n = 2 / (n : ℝ) := by
    unfold variance
    field_simp
    ring
  have hle : variance n ≤ 2 := by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hn'.le]
  have ha := Real.one_le_sqrt.mpr hv
  have hab := sqrt_le_sqrt hle
  refine (N.scale_lipschitz ha hab t).trans ?_
  rw [← he]
  nlinarith [sq_sqrt (zero_le_one.trans hv), sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

def cdf (E : Experiment) (i : ℕ) (t : ℝ) := E.P.real {ω | E.oracle i ω ≤ t}

def fourth (E : Experiment) (i : ℕ) := ∫ ω, (E.oracle i ω)^4 ∂E.P

/-- The external comparison inputs are written at the actual marginal
distributions. Döbler (2024), Corollary 2.2 for order two, supplies the
first bound for a symmetric completely degenerate statistic with a finite
fourth moment and variance 2(n-1)/n. The classical Berry–Esseen bound
applied to J independent centered normal squares supplies the second. -/
structure Comparisons (E : Experiment) (n i : ℕ) (D : ChiSquare) (N : Normal) (C : ℝ) :
    Prop where
  dobler : ∀ t : ℝ, |cdf E i t - N.cdf (t / √(variance n))| ≤
    12 * √|fourth E i / (variance n)^2 - 3| + 38 / √(n : ℝ)
  berryEsseen : ∀ t : ℝ, |N.cdf (t / √2) - (1 - D.tail t)| ≤ C / D.s

def constant (B C : ℝ) := 12 * √(96 + 880 * B) + 40 + C

theorem distance {E : Experiment} {n i : ℕ} {D : ChiSquare} {N : Normal} {B C : ℝ}
    (hn : 4 ≤ n) (hj : D.s ^ 2 ≤ n) (hB : 0 ≤ B)
    (hx : Moments.Expansion n (D.s ^ 2) B (fourth E i))
    (hc : Comparisons E n i D N C) (t : ℝ) :
    |cdf E i t - (1 - D.tail t)| ≤ constant B C / D.s := by
  have h := D.spos
  have he := Moments.fourth hn (by positivity : 0 < D.s ^ 2) hj hB hx
  have hs := sqrt_le_sqrt he
  rw [sqrt_div (by positivity), sqrt_sq h.le] at hs
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : D.s ≤ √(n : ℝ) := by simpa only [sqrt_sq h.le] using sqrt_le_sqrt hj
  have hj'' : D.s ≤ (n : ℝ) := hj'.trans (sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have h1 := (hc.dobler t).trans (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 12))
    (div_le_div_of_nonneg_left (by norm_num) h hj'))
  have h2 := (N.rescale hn t).trans (div_le_div_of_nonneg_left (by norm_num) h hj'')
  have h3 := hc.berryEsseen t
  have h4 := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  refine ((abs_sub_le _ _ _).trans (add_le_add h4 h3)).trans (le_of_eq ?_)
  unfold constant
  ring

/-- The fixed ratio between neighboring inverse square roots. -/
def q := (√2)⁻¹

theorem q_range : q ∈ Set.Ico (0 : ℝ) 1 := by
  have h : 1 < √2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  exact ⟨inv_nonneg.mpr (sqrt_nonneg _), inv_lt_one_of_one_lt₀ h⟩

theorem dyadic {G : Grid} {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i ∈ G.slots n, (G.law n i).s ^ 2 = (G.law n 0).s ^ 2 * 2 ^ i) :
    (∑ i ∈ G.slots n, A / (G.law n i).s) ≤ A / (G.law n 0).s * (1 / (1 - q)) := by
  have hs := (G.law n 0).spos
  have hf (i : ℕ) (hi : i ∈ G.slots n) :
      A / (G.law n i).s = A / (G.law n 0).s * q ^ i := by
    have h' : (G.law n i).s = (G.law n 0).s * (√2)^i := by
      apply (sq_eq_sq₀ (G.law n i).spos.le (by positivity)).mp
      rw [h i hi, mul_pow, ← pow_mul, mul_comm i 2, pow_mul, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h', q, inv_pow, div_mul_eq_div_div, div_eq_mul_inv (A / _)]
  rw [sum_congr rfl hf, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (Transfer.geometric q_range.1 q_range.2 _) (div_nonneg hA hs.le)


/-- Remaining hypotheses for B.12, indexed by the triangular experiment. -/
structure Data (E : ℕ → Experiment) (G : Grid) (N : Normal) (B C : ℝ) : Prop where
  hB : 0 ≤ B
  hC : 0 ≤ C
  dim : ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
    (G.law n i).s ^ 2 = (G.law n 0).s ^ 2 * 2 ^ i ∧ (G.law n i).s ^ 2 ≤ n
  expand : ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
    Moments.Expansion n ((G.law n i).s ^ 2) B (fourth (E n) i)
  compare : ∀ᶠ n in atTop, ∀ i ∈ G.slots n, Comparisons (E n) n i (G.law n i) N C

theorem approximation {E : ℕ → Experiment} {G : Grid} {N : Normal} {B C : ℝ}
    (g : G.Growth) (h : Data E G N B C) :
    ∃ err : ℕ → ℕ → ℝ, (∀ᶠ n in atTop, (E n).marginal G n (err n)) ∧
      Tendsto (fun n => ∑ i ∈ G.slots n, err n i) atTop (𝓝 0) := by
  refine ⟨fun n i => constant B C / (G.law n i).s, ?_, ?_⟩
  · filter_upwards [h.dim, h.expand, h.compare, eventually_ge_atTop 4] with n hd hx hc hn
    intro i hi
    exact distance hn (hd i hi).2 h.hB (hx i hi) (hc i hi)
  · have hC := h.hC
    have hc : 0 ≤ constant B C := by unfold constant; positivity
    have hs : Tendsto (fun n => (G.law n 0).s) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ scale_top
      filter_upwards [Grid.degrees g] with n hn
      exact hn 0 (Grid.mem_slots.mpr (Nat.zero_le _))
    have hu := ((tendsto_const_nhds (x := constant B C)).div_atTop hs).mul_const (1 / (1 - q))
    rw [zero_mul] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact Eventually.of_forall (fun n => sum_nonneg (fun i _ =>
        div_nonneg hc (G.law n i).spos.le))
    · filter_upwards [h.dim] with n hn
      exact dyadic hc (fun i hi => (hn i hi).1)

end AHT.Size.Marginal
