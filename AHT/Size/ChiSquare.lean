import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Normalized chi-square quantiles and local tail probabilities

Here `s = √J`, `L = √(log log n)`. The density is parametrized by its log normalizer
because this constant drops out of the derivative. All intervals used in the proof
are strictly inside the support. We integrate the density on the right interval and then on the band.
-/

noncomputable section
open Real Set

namespace AHT.Size

def logDensity (s k t : ℝ) : ℝ :=
  k + (s ^ 2 / 2 - 1) * log (s * (s + t)) - s * (s + t) / 2

def score (s t : ℝ) : ℝ := -(s * t + 2) / (2 * (s + t))

/-- Survival function and upper quantile for the normalized chi-square law.
The density specification uses the gamma change of variables on the open support. -/
structure ChiSquare where
  s : ℝ
  k : ℝ
  tail : ℝ → ℝ
  critical : ℝ → ℝ
  spos : 0 < s
  nonneg : ∀ t, 0 ≤ tail t
  antitone : Antitone tail
  deriv : ∀ t, -s < t → HasDerivAt tail (-exp (logDensity s k t)) t
  quantile : ∀ a, 0 < a → a < 1 → tail (critical a) = a

/-- Laurent and Massart (2000), Lemma 1, p. 1325. Upper tail at arbitrary
positive x and lower tail at x = 1, both in standardized coordinates. -/
structure LaurentMassart (D : ChiSquare) : Prop where
  upper : ∀ x : ℝ, 0 < x → D.tail (2 * √x + 2 * x / D.s) ≤ exp (-x)
  lower : 1 - D.tail (-2) ≤ exp (-1)

theorem score_deriv {s t : ℝ} (k : ℝ) (hs : 0 < s) (ht : -s < t) :
    HasDerivAt (logDensity s k) (score s t) t := by
  have hp : 0 < s + t := by linarith
  have hv := ((hasDerivAt_id' t).const_add s).const_mul s
  have hl := (hv.log (mul_pos hs hp).ne').const_mul (s ^ 2 / 2 - 1)
  convert (hl.const_add k).sub (hv.div_const 2) using 1
  unfold score
  field_simp
  ring

theorem score_bound {s t L : ℝ} (hs : 6 ≤ s) (hL : 1 ≤ L)
    (ht : -3 ≤ t) (ht' : t ≤ 9 * L) : |score s t| ≤ 10 * L := by
  have hs' : 0 < s := by linarith
  have hd : s ≤ 2 * (s + t) := by linarith
  have hL' : 0 < L := by linarith
  rw [score, abs_div, abs_neg, abs_of_pos (hs'.trans_le hd), div_le_iff₀ (hs'.trans_le hd)]
  calc
    |s * t + 2| ≤ |s * t| + |(2 : ℝ)| := abs_add_le _ _
    _ = s * |t| + 2 := by rw [abs_mul, abs_of_pos hs', abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ s * (9 * L) + 2 := by
      have h : |t| ≤ 9 * L := abs_le.mpr ⟨by linarith, ht'⟩
      gcongr
    _ ≤ 10 * L * s := by nlinarith
    _ ≤ 10 * L * (2 * (s + t)) := by gcongr

namespace ChiSquare

theorem critical_antitone (D : ChiSquare) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hab : a ≤ b) : D.critical b ≤ D.critical a := by
  rcases hab.eq_or_lt with h|h
  · rw [h]
  by_contra! hf
  have hm := D.antitone hf.le
  rw [D.quantile _ ha (h.trans hb), D.quantile _ (ha.trans h) hb] at hm
  exact h.not_ge hm

theorem drop (D : ChiSquare) {a b : ℝ} (ha : -D.s < a) (hab : a < b) :
    ∃ t ∈ Ioo a b, D.tail a - D.tail b = exp (logDensity D.s D.k t) * (b - a) := by
  have hc : ContinuousOn D.tail (Icc a b) :=
    fun t ht => (D.deriv t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope D.tail
    (fun t => -exp (logDensity D.s D.k t)) hab hc (fun u hu => D.deriv u (ha.trans hu.1))
  refine ⟨t, ht, ?_⟩
  have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
  linarith


/-- The upper comparison uses x = log(1/a), including equality in the tail bound. -/
theorem upper (D : ChiSquare) (lm : LaurentMassart D) {a L : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hL : 1 ≤ L) (hs : L ≤ D.s)
    (hx : log (1 / a) ≤ 2 * L ^ 2) :
    D.critical a ≤ 8 * L := by
  let x := log (1 / a)
  have hL' : 0 < L := by linarith
  have hx' : 0 < x := log_pos ((lt_div_iff₀ ha).mpr (by linarith))
  have he : exp (-x) = a := by rw [show x = -log a by simp [x],neg_neg,exp_log ha]
  have hq : D.critical a ≤ 2 * √x + 2 * x / D.s := by
    by_contra! hf
    have hp := D.spos
    obtain ⟨t,_,ht⟩ := D.drop (by linarith [show 0 < 2 * √x + 2 * x / D.s by positivity]) hf
    have hd := mul_pos (exp_pos (logDensity D.s D.k t)) (sub_pos.mpr hf)
    rw [D.quantile a ha ha'] at ht
    linarith [lm.upper x hx']
  have hx1 : √x ≤ 2 * L := sqrt_le_iff.mpr ⟨by positivity, by unfold x; nlinarith⟩
  have hx2 : 2 * x / D.s ≤ 4 * L := by
    rw [div_le_iff₀ D.spos]
    unfold x
    nlinarith
  linarith

theorem lower (D : ChiSquare) (lm : LaurentMassart D) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1 - exp (-1)) : -2 < D.critical a := by
  by_contra! hf
  have hm := D.antitone hf
  rw [D.quantile _ ha (by linarith [exp_pos (-1)])] at hm
  linarith [lm.lower]

theorem density_integral (D : ChiSquare) {a b : ℝ} (ha : -D.s < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => exp (logDensity D.s D.k x)) MeasureTheory.volume a b ∧
    (∫ x in a..b, exp (logDensity D.s D.k x)) = D.tail a - D.tail b := by
  have hp (x) (hx : x ∈ uIcc a b) : -D.s < x :=
    ha.trans_le (show x ∈ Icc a b by rwa [uIcc_of_le hab] at hx).1
  have hc : ContinuousOn (fun x => exp (logDensity D.s D.k x)) (uIcc a b) :=
    fun x hx => (score_deriv D.k D.spos (hp x hx)).continuousAt.rexp.continuousWithinAt
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume)
  refine ⟨hi,?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => D.deriv x (hp x hx)) hi.neg
  rw [intervalIntegral.integral_neg] at he
  linarith

/-- Uniform comparison of two densities on the interval where the log derivative
is controlled. The width is at most 2/L. -/
theorem density_compare (D : ChiSquare) {L c η t u : ℝ}
    (hs : 6 ≤ D.s) (hL : 1 ≤ L) (hc : -2 < c) (hc' : c ≤ 8 * L)
    (hη : η ≤ 1 / L) (ht : t ∈ Icc (c - η) (c + 1 / L))
    (hu : u ∈ Icc (c - η) (c + 1 / L)) :
    exp (logDensity D.s D.k t) ≤ exp 20 * exp (logDensity D.s D.k u) := by
  let I := Icc (c - η) (c + 1 / L)
  have hL' : 0 < L := by linarith
  have hv : 1 / L ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  have hb (x : ℝ) (hx : x ∈ I) : -3 ≤ x ∧ x ≤ 9 * L :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd : ∀ x ∈ I, HasDerivWithinAt (logDensity D.s D.k) (score D.s x) I x :=
    fun x hx => (score_deriv D.k D.spos (by linarith [(hb x hx).1])).hasDerivWithinAt
  have hs' : ∀ x ∈ I, ‖score D.s x‖ ≤ 10 * L := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact score_bound hs hL (hb x hx).1 (hb x hx).2
  have he := (convex_Icc (c - η) (c + 1 / L)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hs' hu ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  have hw : |t - u| ≤ 2 / L := by
    have h : 2 / L = 1 / L + 1 / L := by ring
    rw [h]
    exact abs_le.mpr ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
  have he' := he.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hm : 10 * L * (2 / L) = 20 := by field_simp; ring
  rw [hm] at he'
  rw [← exp_add, exp_le_exp]
  linarith [(abs_le.mp he').2]

/-- Finite-band version of Lemma B.9. The probability is the drop of the
survival function between the endpoints of the band. -/
theorem band_bound (D : ChiSquare) {L c η : ℝ}
    (hs : 6 ≤ D.s) (hL : 1 ≤ L) (hc : -2 < c) (hc' : c ≤ 8 * L)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / L) :
    D.tail (c - η) - D.tail (c + η) ≤ 2 * exp 20 * D.tail c * (η * L) := by
  rcases hη.eq_or_lt with h|h
  · simp [← h]
  have hL' : 0 < L := by linarith
  have hv : 1 / L ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  have hr : c ≤ c + 1/L := le_add_of_nonneg_right (by positivity)
  obtain ⟨hi,he⟩ := D.density_integral (by linarith) hr
  have hband : c-η ≤ c+η := by linarith
  obtain ⟨hi',he'⟩ := D.density_integral (by linarith) hband
  have point (t : ℝ) (ht : t ∈ Icc (c-η) (c+η)) :
      exp (logDensity D.s D.k t) ≤ exp 20 * (D.tail c * L) := by
    have hcomp := intervalIntegral.integral_mono_on hr
      (intervalIntegrable_const (c := exp (logDensity D.s D.k t))) (hi.const_mul (exp 20))
      (fun u hu => D.density_compare hs hL hc hc' hη'
        ⟨ht.1,by linarith [ht.2]⟩ ⟨by linarith [hu.1],hu.2⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
      intervalIntegral.integral_const_mul,he,one_div,inv_mul_eq_div] at hcomp
    rw [← mul_assoc,← div_le_iff₀ hL']
    exact hcomp.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (D.nonneg _)) (exp_pos _).le)
  have hm := intervalIntegral.integral_mono_on hband hi'
    (intervalIntegrable_const (c := exp 20 * (D.tail c * L))) point
  rw [he',intervalIntegral.integral_const,smul_eq_mul] at hm
  exact hm.trans_eq (by ring)

/-- One-sided tail bound for the shifted rejection threshold. -/
theorem shifted (D : ChiSquare) (lm : LaurentMassart D) {a L η : ℝ}
    (hs : 6 ≤ D.s) (hL : 1 ≤ L) (hLs : L ≤ D.s)
    (ha : 0 < a) (ha' : a < 1 - exp (-1)) (hx : log (1 / a) ≤ 2 * L ^ 2)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / L) :
    D.tail (D.critical a - η) ≤ a * (1 + 2 * exp 20 * (η * L)) := by
  have ha1 : a < 1 := by linarith [exp_pos (-1)]
  have hc := D.lower lm ha ha'
  have hc' := D.upper lm ha ha1 hL hLs hx
  have hb := D.band_bound hs hL hc hc' hη hη'
  have hm := D.antitone (le_add_of_nonneg_right (a := D.critical a) hη)
  rw [D.quantile _ ha ha1] at hb hm
  linarith

end ChiSquare

end AHT.Size
