import AHT.Power.AdaptiveCanonical
import AHT.UpperBound.Threshold
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Whitened instruments and the conditional moment in L²

The dictionary is a measurable vector b(W) with identity population
Gram matrix. The map v ↦ ⟨v,b(W)⟩ is an isometry into L² of the original
sample space. Its adjoint applied to E[ρ|W] has the score coordinates.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks
open scoped RealInnerProductSpace

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
  {j k r : ℕ} {B : ℝ}

structure Dictionary (D : Design I X W Z) (μ : Measure Z) (k : ℕ) (B : ℝ) where
  b : W → Vec k
  meas : StronglyMeasurable b
  bound : ∀ w, ‖b w‖ ≤ B*√k
  gram : ∀ i l, (∫ z, b (D.w z) i * b (D.w z) l ∂μ) = if i = l then 1 else 0

namespace Dictionary

variable (T : Dictionary D μ k B)

theorem coordinate (i : Fin k) : MemLp (fun z => T.b (D.w z) i) 2 μ := by
  have hm : StronglyMeasurable (fun z => T.b (D.w z) i) :=
    (PiLp.continuous_apply _ _ i).comp_stronglyMeasurable
      (T.meas.comp_measurable D.w_meas)
  exact MemLp.of_bound hm.aestronglyMeasurable (B*√k)
    (.of_forall fun z => (PiLp.norm_apply_le (T.b (D.w z)) i).trans (T.bound _))

theorem white (v : Vec k) :
    (∫ z, ⟪v,T.b (D.w z)⟫^2 ∂μ) = ‖v‖^2 := by
  simpa only [PiLp.inner_apply,Real.inner_apply,linearForm] using
    linearForm_sq v T.coordinate T.gram

omit [IsProbabilityMeasure μ] in
theorem direction_meas (v : Vec k) : StronglyMeasurable[D.info]
    (fun z => ⟪v,T.b (D.w z)⟫) :=
  stronglyMeasurable_const.inner (T.meas.comp_measurable (Measurable.of_comap_le le_rfl))

theorem direction_lp (v : Vec k) : MemLp (fun z => ⟪v,T.b (D.w z)⟫) 2 μ := by
  refine MemLp.of_bound ((T.direction_meas v).mono D.info_le).aestronglyMeasurable
    (‖v‖ * (B*√k)) (.of_forall fun z => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.bound _) (norm_nonneg _))

def synthesis : Vec k →ₗ[ℝ] Lp ℝ 2 μ where
  toFun v := (T.direction_lp v).toLp _
  map_add' v w := by
    have he : (fun z => ⟪v+w,T.b (D.w z)⟫) =
        (fun z => ⟪v,T.b (D.w z)⟫) + (fun z => ⟪w,T.b (D.w z)⟫) := by
      funext z
      exact inner_add_left _ _ _
    exact Lp.ext ((T.direction_lp (v+w)).coeFn_toLp.trans <|
      he.eventuallyEq.trans (((T.direction_lp v).coeFn_toLp.add
        (T.direction_lp w).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' a v := by
    have he : (fun z => ⟪a • v,T.b (D.w z)⟫) = a • (fun z => ⟪v,T.b (D.w z)⟫) := by
      funext z
      exact real_inner_smul_left _ _ _
    refine Lp.ext ((T.direction_lp (a • v)).coeFn_toLp.trans ?_)
    refine he.eventuallyEq.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(T.direction_lp v).coeFn_toLp] with z hz
    simp only [Pi.smul_apply,hz,RingHom.id_apply]

theorem synthesis_ae (v : Vec k) :
    ⇑(T.synthesis v) =ᵐ[μ] fun z => ⟪v,T.b (D.w z)⟫ :=
  (T.direction_lp v).coeFn_toLp

def isometry : Vec k →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toLinearMap := T.synthesis
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← T.white v]
    refine integral_congr_ae ?_
    filter_upwards [T.synthesis_ae v] with z hz
    simp only [Real.inner_apply,hz,sq]

theorem dual (v : Vec k) (i : I) :
    ⟪T.isometry v,D.moment μ i⟫ = ∫ z, ⟪v,T.b (D.w z)⟫*D.score i z ∂μ := by
  let g := fun z => ⟪v,T.b (D.w z)⟫
  have hi : Integrable (g * D.score i) μ := (T.direction_lp v).integrable_mul (D.score_mem μ i)
  have he := condExp_mul_of_stronglyMeasurable_left (T.direction_meas v) hi
    ((D.score_mem μ i).integrable (by norm_num))
  change ⟪T.synthesis v,D.moment μ i⟫ = ∫ z, (g*D.score i) z ∂μ
  rw [← integral_condExp D.info_le,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [T.synthesis_ae v,D.moment_ae μ i,he] with z hz hz' ht
  rw [Real.inner_apply,hz,hz']
  exact ht.symm

end Dictionary
end
end AHT.Power
