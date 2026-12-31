import AHT.Common.Approximation.Weighted

/-! On all of L², a translation multiplies the spectrum by a phase,
and a diagonal change of scale acts by the inverse diagonal map. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Examples Spectrum FourierSpace FourierTransform
noncomputable section
namespace AHT.Common.Approximation.Affine

variable {d : ℕ} (L : Euclidean d ≃L[ℝ] Euclidean d) (a : Euclidean d)

def jac := ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|

theorem jac_ne : jac L ≠ ⊤ := ENNReal.ofReal_ne_top

theorem transport : MeasurePreserving L volume (jac L • volume) := by
  have hn : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
  exact ⟨L.continuous.measurable,Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn⟩

def composition : Pull (volume : Measure (Euclidean d)) (volume : Measure (Euclidean d)) where
  map x := L x - a
  measurable := (L.continuous.sub continuous_const).measurable
  factor := jac L
  finite := jac_ne _
  dominated := (((measurePreserving_sub_right volume a).smul_measure (jac L)).comp
    (transport L)).map_eq.le

def inverse : Pull (volume : Measure (Euclidean d)) (volume : Measure (Euclidean d)) where
  map := L.symm
  measurable := L.symm.continuous.measurable
  factor := jac L.symm
  finite := jac_ne _
  dominated := (transport L.symm).map_eq.le

def twist (F : Coeff d) (x : Euclidean d) := phase x a * F x

theorem twist_norm (F : Coeff d) (x : Euclidean d) : ‖twist a F x‖ = ‖F x‖ := by
  rw [twist,norm_mul,phase_norm,one_mul]

theorem twist_mem (F : Coeff d) : MemLp (twist a F) 2 := by
  have hc : Continuous (fun x => phase x a) :=
    phase_continuous.comp (continuous_id.prodMk continuous_const)
  exact (Lp.memLp F).mono (hc.aestronglyMeasurable.mul (Lp.memLp F).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => (twist_norm a F x).le)

def modLinear : Coeff d →ₗ[ℝ] Coeff d where
  toFun F := (twist_mem a F).toLp _
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(twist_mem a (F+G)).coeFn_toLp,Lp.coeFn_add
      ((twist_mem a F).toLp _) ((twist_mem a G).toLp _),Lp.coeFn_add F G,
      (twist_mem a F).coeFn_toLp,(twist_mem a G).coeFn_toLp] with x hh hg he hf hi
    rw [hh,hg,Pi.add_apply,hf,hi,twist,he,Pi.add_apply,mul_add]
    rfl
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [(twist_mem a (c • F)).coeFn_toLp,Lp.coeFn_smul c
      ((twist_mem a F).toLp _),Lp.coeFn_smul c F,(twist_mem a F).coeFn_toLp]
      with x hh hg he hf
    change _ = (c • (twist_mem a F).toLp _) x
    rw [hh,hg,Pi.smul_apply,hf,twist,he,Pi.smul_apply,mul_smul_comm]
    rfl

def modulation : Coeff d →L[ℝ] Coeff d :=
  (modLinear a).mkContinuous 1 (by
    have h : ∀ F : Coeff d, ‖(twist_mem a F).toLp _‖ = ‖F‖ := by
      intro F
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← integral_L2,← integral_L2]
      apply integral_congr_ae
      filter_upwards [(twist_mem a F).coeFn_toLp] with x hx
      rw [hx,twist_norm]
    intro F
    rw [one_mul]; exact (h F).le)

def rescale : Coeff d →L[ℝ] Coeff d :=
  (jac L).toReal • ((inverse L).op.comp (modulation a))

theorem rescale_ae (F : Coeff d) :
    ∀ᵐ x ∂volume, rescale L a F x = (jac L).toReal • twist a F (L.symm x) := by
  filter_upwards [Lp.coeFn_smul (jac L).toReal ((inverse L).op (modulation a F)),
    (inverse L).op_ae (modulation a F),
    (inverse L).quasi.ae_eq (twist_mem a F).coeFn_toLp] with x hx hh ha
  change ((jac L).toReal • (inverse L).op (modulation a F)) x = _
  rw [hx,Pi.smul_apply,hh]
  exact congrArg ((jac L).toReal • ·) ha

theorem rescale_norm (F : Coeff d) :
    ∀ᵐ x ∂volume, ‖rescale L a F x‖ = (jac L).toReal * ‖F (L.symm x)‖ := by
  filter_upwards [rescale_ae L a F] with x hx
  rw [hx,norm_smul,norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,twist_norm]

end AHT.Common.Approximation.Affine
