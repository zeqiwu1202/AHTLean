import AHT.Common.Approximation.Cube

/-! Bounded densities and affine changes of variables share the
same pullback operation on L² equivalence classes. -/
open MeasureTheory Real
noncomputable section
namespace AHT.Common.Approximation

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {ν : Measure Y}

structure Pull (μ : Measure X) (ν : Measure Y) where
  map : X → Y
  measurable : Measurable map
  factor : ENNReal
  finite : factor ≠ ⊤
  dominated : μ.map map ≤ factor • ν

namespace Pull
variable (P : Pull μ ν)

theorem quasi : Measure.QuasiMeasurePreserving P.map μ ν :=
  ⟨P.measurable,Measure.absolutelyContinuous_of_le_smul P.dominated⟩

omit [InnerProductSpace ℝ E] in
theorem map_mem (f : Lp E 2 ν) : MemLp (⇑f) 2 (μ.map P.map) :=
  (Lp.memLp f).of_measure_le_smul P.finite P.dominated

def linear : Lp E 2 ν →ₗ[ℝ] Lp E 2 μ where
  toFun f := ((P.map_mem f).comp_of_map P.measurable.aemeasurable).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (((P.map_mem (f+g)).comp_of_map P.measurable.aemeasurable).coeFn_toLp).trans
      (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [P.quasi.ae_eq (Lp.coeFn_add f g),
      ((P.map_mem f).comp_of_map P.measurable.aemeasurable).coeFn_toLp,
      ((P.map_mem g).comp_of_map P.measurable.aemeasurable).coeFn_toLp] with x hx hl hr
    simp only [Pi.add_apply,hl,hr]
    exact hx
  map_smul' a f := by
    apply Lp.ext
    refine (((P.map_mem (a • f)).comp_of_map P.measurable.aemeasurable).coeFn_toLp).trans
      (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul a _).symm)
    filter_upwards [P.quasi.ae_eq (Lp.coeFn_smul a f),
      ((P.map_mem f).comp_of_map P.measurable.aemeasurable).coeFn_toLp] with x hx hl
    simp only [Pi.smul_apply,hl]
    exact hx

theorem linear_ae (f : Lp E 2 ν) : ⇑(P.linear f) =ᵐ[μ] (⇑f ∘ P.map) :=
  ((P.map_mem f).comp_of_map P.measurable.aemeasurable).coeFn_toLp

theorem norm_sq (f : Lp E 2 ν) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem pulled_sq (f : Lp E 2 ν) :
    ‖P.linear f‖^2 = ∫ y, ‖f y‖^2 ∂μ.map P.map := by
  have h : AEStronglyMeasurable (fun y => ‖f y‖^2) (μ.map P.map) :=
    (P.map_mem f).aestronglyMeasurable.norm.pow 2
  rw [norm_sq,integral_map P.measurable.aemeasurable h]
  apply integral_congr_ae
  filter_upwards [P.linear_ae f] with x hx
  rw [hx]; rfl

private theorem root_bound {a b : ℝ} {c : ENNReal}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 ≤ c.toReal * b^2) :
    a ≤ √c.toReal * b := by
  have he := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha,Real.sqrt_mul ENNReal.toReal_nonneg,Real.sqrt_sq hb] at he

theorem upper (f : Lp E 2 ν) : ‖P.linear f‖ ≤ √P.factor.toReal * ‖f‖ := by
  apply root_bound (norm_nonneg _) (norm_nonneg _)
  rw [P.pulled_sq,norm_sq]
  have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  exact (integral_mono_measure P.dominated (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (h.smul_measure P.finite)).trans_eq (integral_smul_measure _ _)

theorem lower (f : Lp E 2 ν) {c : ENNReal} (hc : c ≠ ⊤) (h : ν ≤ c • μ.map P.map) :
    ‖f‖ ≤ √c.toReal * ‖P.linear f‖ := by
  apply root_bound (norm_nonneg _) (norm_nonneg _)
  rw [P.pulled_sq,norm_sq]
  have hi := (memLp_two_iff_integrable_sq_norm
    (P.map_mem f).aestronglyMeasurable).mp (P.map_mem f)
  exact (integral_mono_measure h (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hi.smul_measure hc)).trans_eq (integral_smul_measure _ _)

def op : Lp E 2 ν →L[ℝ] Lp E 2 μ :=
  P.linear.mkContinuous _ P.upper

theorem op_ae (f : Lp E 2 ν) : ⇑(P.op f) =ᵐ[μ] (⇑f ∘ P.map) := P.linear_ae f

end Pull
end AHT.Common.Approximation
