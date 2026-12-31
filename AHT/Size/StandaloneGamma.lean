import AHT.Size.ScanBridge

/-! Exponential tilting for the actual gamma reference measures. -/
open MeasureTheory ProbabilityTheory Real Set
noncomputable section
namespace AHT.Size.GammaLaw

theorem tilt_eq {a r : ℝ} (hr : 0 < r) (z : ℝ) :
    gammaPDFReal a (1/2) z =
      exp (-a * log r + (r-1)*z/2) * gammaPDFReal a (r/2) z := by
  unfold gammaPDFReal
  split
  · rw [rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),
      rpow_def_of_pos (by positivity : (0:ℝ)<r/2), log_div one_ne_zero (by norm_num),
      log_div hr.ne' (by norm_num),log_one]
    have hh : exp ((0 - log 2) * a) * exp (-(1 / 2 * z)) =
        exp (-a * log r + (r-1)*z/2) * exp ((log r - log 2) * a) * exp (-(r / 2 * z)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      ring
    calc
      _ = (exp ((0 - log 2) * a) * exp (-(1 / 2 * z))) / Gamma a * z^(a-1) := by ring
      _ = _ := by rw [hh]; ring
  · rw [mul_zero]

/-- The tilted density integrates to one, so a pointwise likelihood ratio
bound on the event gives the same bound on its probability. -/
theorem tilt {k r x : ℝ} (hk : 0 < k) (hr : 0 < r) {E : Set ℝ}
    (hE : MeasurableSet E)
    (h : ∀ z ∈ E, -(k/2) * log r + (r-1)*z/2 ≤ -x) :
    (law √k).real E ≤ exp (-x) := by
  have ha : 0 < k/2 := by positivity
  have hr' : 0 < r/2 := by positivity
  suffices (law √k) E ≤ ENNReal.ofReal (exp (-x)) by
    simpa only [Measure.real, ENNReal.toReal_ofReal (exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top this
  rw [law, sq_sqrt hk.le, gammaMeasure, withDensity_apply _ hE]
  calc
    _ ≤ ∫⁻ z in E, ENNReal.ofReal (exp (-x)) * gammaPDF (k/2) (r/2) z := by
      refine setLIntegral_mono' hE ?_
      intro z hz
      rw [gammaPDF,gammaPDF, ← ENNReal.ofReal_mul (exp_pos _).le, tilt_eq hr]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (h z hz)) (gammaPDFReal_nonneg ha hr' z))
    _ ≤ ∫⁻ z, ENNReal.ofReal (exp (-x)) * gammaPDF (k/2) (r/2) z :=
      setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gammaPDF_eq_one ha hr',mul_one]

end AHT.Size.GammaLaw
