import AHT.Size.Gamma

/-! Exact survival probabilities and rejection at a critical value. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel
open GammaLaw ProbabilityTheory

def pvalue (D W : ℝ) := (law (Real.sqrt D)).real (Ici (D + Real.sqrt D * W))

theorem pvalue_eq {D : ℝ} (hd : 0 < D) (W : ℝ) :
    pvalue D W = (canonical (Real.sqrt_pos.mpr hd)).tail W := by
  let s := Real.sqrt D
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  letI : NoAtoms (law s) := noAtoms_withDensity _
  have he : {x | W < (x - s^2)/s} = Ioi (D+s*W) := by
    ext x
    rw [mem_setOf_eq,lt_div_iff₀ hs,mem_Ioi,show s^2 = D from Real.sq_sqrt hd.le]
    constructor <;> intro h <;> linarith
  rw [← tail_probability hs,he,measureReal_congr (Ioi_ae_eq_Ici (μ := law s))]
  rfl

theorem pvalue_anti {D : ℝ} (hd : 0 < D) : Antitone (pvalue D) := by
  intro x y h
  rw [pvalue_eq hd,pvalue_eq hd]
  exact (canonical _).antitone h

theorem support_tail {s : ℝ} (hs : 0 < s) : (canonical hs).tail (-s) = 1 := by
  change survival s (-s) = _
  rw [survival,add_neg_cancel,mul_zero,law,cdf_gammaMeasure_eq_integral
    (by positivity : 0 < s^2/2) (by norm_num : (0:ℝ) < 1/2),
    ← Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := (volume : Measure ℝ)) (a := 0))]
  have he : ∫ x in Iio (0:ℝ), gammaPDFReal (s^2/2) (1/2) x = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact if_neg (not_le.mpr hx)
  rw [he,sub_zero]

theorem reject_iff {D a : ℝ} (hd : 0 < D) (ha : 0 < a) (ha' : a < 1) (W : ℝ) :
    pvalue D W ≤ a ↔ (canonical (Real.sqrt_pos.mpr hd)).critical a ≤ W := by
  rw [pvalue_eq hd]
  let A := canonical (Real.sqrt_pos.mpr hd)
  have hq := A.quantile a ha ha'
  have hp : -A.s < A.critical a := by
    by_contra! h
    have he : A.tail (-A.s) = 1 := support_tail _
    exact ha'.not_ge (he.symm.trans_le ((A.antitone h).trans_eq hq))
  have ht : StrictAntiOn A.tail (Ioi (-A.s)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact fun x hx => (A.deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [(A.deriv x (interior_subset hx)).deriv]
      exact neg_neg_of_pos (Real.exp_pos _)
  constructor
  · intro h
    by_contra! hh
    by_cases hs : -A.s < W
    · exact h.not_gt (hq.symm.trans_lt (ht hs hp hh))
    · have he : A.tail (-A.s) = 1 := support_tail _
      exact ha'.not_ge (he.symm.trans_le ((A.antitone (le_of_not_gt hs)).trans h))
  · intro h
    exact (A.antitone h).trans_eq hq

end AHT.Applications.Engel
