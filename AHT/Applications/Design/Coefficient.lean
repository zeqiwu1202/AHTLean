import AHT.Applications.Design.Negative

/-! Integration of the product of two choice probabilities against
the signed Gaussian coefficient. The negative integral over the image
of the change of variables already compensates the full positive tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace OwnPrice
variable {I : Type} [Fintype I] {a t : ℝ}

theorem left_deriv (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt left (slope x) (Ioi 0) x := by
  have h : 0 < x := hx
  have he := ((((hasDerivAt_id' x).const_add 1).inv (by positivity)).sub_const 1)
  unfold left slope
  simpa only [neg_div,one_div,Pi.inv_apply] using he.hasDerivWithinAt (s := Ioi 0)

theorem left_inj : InjOn left (Ioi 0) := by
  intro x _ y _ h
  simpa [left] using h

theorem comparison {f : ℝ → ℝ} (hn : ∀ x ≤ 0, f x ≤ 0)
    (h : ∀ x > 0, f x ≤ -(|slope x| * f (left x))) : (∫ x, f x) ≤ 0 := by
  by_cases hi : Integrable f
  · have hsub : left '' Ioi 0 ⊆ Iic 0 := by
      rintro _ ⟨x,hx,rfl⟩
      exact (left_range hx).2
    have hle : (∫ x in left '' Ioi 0, -f x) ≤ ∫ x in Iic 0, -f x := by
      apply setIntegral_mono_set hi.neg.integrableOn _ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      exact neg_nonneg.mpr (hn x hx)
    have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi left_deriv left_inj f
    have hj := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      left_deriv left_inj f).mp hi.integrableOn
    rw [integral_neg,integral_neg,hc] at hle
    have h' := setIntegral_mono_on hi.integrableOn hj.neg measurableSet_Ioi
      (fun x hx => h x hx)
    simp only [Pi.neg_apply,integral_neg] at h'
    rw [← integral_add_compl measurableSet_Ioi hi,compl_Ioi]
    linarith
  exact (integral_undef hi).le

theorem signed_pair (p r : I → ℝ) (hr : ∀ j, r j ∈ Icc (-3:ℝ) 2)
    (hn : Fintype.card I ≤ 26) (i j : I) {m : ℝ} (hm : m ≤ -1) :
    (∫ a, a * pair p r i j a ∂gaussianReal m Logit.variance) ≤ 0 := by
  rw [integral_gaussianReal_eq_integral_smul (by unfold Logit.variance; norm_num)]
  apply comparison
  · intro a ha
    exact mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg _ _ _)
      (mul_nonpos_of_nonpos_of_nonneg ha (mul_nonneg (positive _ _).le (positive _ _).le))
  exact fun _ ha => net p r hr hn i j hm ha

end OwnPrice
end AHT.Applications.Design
