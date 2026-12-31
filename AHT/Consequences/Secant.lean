import AHT.Core.Density
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Secant identity with merely measurable conditional densities

The affine change of variable includes negative and zero increments. No
pointwise differentiation of the conditional distribution is needed. -/
open MeasureTheory Filter Set
noncomputable section

namespace AHT.Design.ConditionalDensity

theorem cdf_difference {f : ℝ → ℝ} (hf : Integrable f volume) (a b : ℝ) :
    (∫ y in Iic b, f y) - (∫ y in Iic a, f y) =
      (∫ t in (0:ℝ)..1, f (a + t * (b-a))) * (b-a) := by
  rw [intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  simpa only [smul_eq_mul, zero_mul, add_zero, one_mul,
    show a + (b-a) = b by ring, mul_comm (b-a)] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (b-a) a).symm

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {D : Design H X W Z} {μ : Measure Z}
    {B : ℝ} (F : D.ConditionalDensity μ B)

def secant (h φ : H) (x : X) (w : W) : ℝ :=
  ∫ t in (0:ℝ)..1, F.f (x,w,D.eval h x + t * (D.eval φ x - D.eval h x))

theorem secant_measurable (h φ : H) :
    Measurable (fun p : X × W => F.secant h φ p.1 p.2) := by
  let f : (X × W) × ℝ → ℝ := fun p =>
    F.f (p.1.1,p.1.2,D.eval h p.1.1 + p.2 * (D.eval φ p.1.1 - D.eval h p.1.1))
  have hf : Measurable f := F.measurable.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk (((D.eval_meas h).comp measurable_fst.fst).add
      (measurable_snd.mul (((D.eval_meas φ).comp measurable_fst.fst).sub
        ((D.eval_meas h).comp measurable_fst.fst))))))
  simp only [secant,intervalIntegral.integral_of_le zero_le_one]
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

theorem secant_bounds (h φ : H) (x : X) (w : W) :
    F.secant h φ x w ∈ Icc (0:ℝ) B := by
  let f := fun t : ℝ => F.f (x,w,D.eval h x + t * (D.eval φ x - D.eval h x))
  have hf : Measurable f := F.measurable.comp (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.add (measurable_id.mul measurable_const))))
  have hi : IntegrableOn f (Ioc 0 1) := by
    exact (integrable_const B).mono' hf.aestronglyMeasurable
      (.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (F.bounds _ _ _).1]
        exact (F.bounds _ _ _).2)
  rw [secant,intervalIntegral.integral_of_le zero_le_one]
  refine ⟨integral_nonneg fun t => (F.bounds _ _ _).1, ?_⟩
  calc
    _ ≤ ∫ _ in Ioc (0:ℝ) 1, B :=
      integral_mono hi (integrable_const _) fun _ => (F.bounds _ _ _).2
    _ = B := by simp [Real.volume_real_Ioc]

theorem cdf (h : H) :
    μ[(D.below h).indicator (fun _ => (1 : ℝ)) | D.xwInfo] =ᵐ[μ]
      fun z => ∫ t in Iic (D.eval h (D.x z)), F.f (D.x z,D.w z,t) :=
  F.conditional {p | p.2.2 ≤ D.eval h p.1}
    (measurableSet_le measurable_snd.snd ((D.eval_meas h).comp measurable_fst))

variable [IsProbabilityMeasure μ]

def weightedDifference (h φ : H) (z : Z) : ℝ :=
  F.secant h φ (D.x z) (D.w z) * (D.eval φ (D.x z) - D.eval h (D.x z))

theorem difference_ae (h φ : H) :
    μ[D.score φ - D.score h | D.xwInfo] =ᵐ[μ] F.weightedDifference h φ := by
  have hi (g : H) : Integrable ((D.below g).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (D.below_meas g)
  have hscore : D.score φ - D.score h =
      (D.below φ).indicator (fun _ => (1 : ℝ)) -
      (D.below h).indicator (fun _ => (1 : ℝ)) := by
    ext z
    simp [score]
  rw [hscore]
  refine (condExp_sub (hi φ) (hi h) D.xwInfo).trans ?_
  refine (EventuallyEq.sub (F.cdf φ) (F.cdf h)).trans ?_
  exact .of_forall fun z => cdf_difference (F.integrable (D.x z) (D.w z)) _ _

theorem weighted_mem (h φ : H) : MemLp (F.weightedDifference h φ) 2 μ :=
  (((D.score_mem μ φ).sub (D.score_mem μ h)).condExp (m := D.xwInfo)).ae_eq
    (F.difference_ae h φ)

def weightedMoment (h φ : H) : Lp ℝ 2 μ :=
  ((F.weighted_mem h φ).condExp (m := D.info)).toLp _

theorem secant_difference (h φ : H) :
    D.moment μ φ - D.moment μ h = F.weightedMoment h φ := by
  apply Lp.ext
  have ht := condExp_condExp_of_le (μ := μ) (f := D.score φ - D.score h)
      (show D.info ≤ D.xwInfo from le_sup_right) D.xwInfo_le
  have hf := (D.score_mem μ φ).integrable (by norm_num)
  have hg := (D.score_mem μ h).integrable (by norm_num)
  refine (Lp.coeFn_sub _ _).trans ?_
  refine (EventuallyEq.sub (D.moment_ae μ φ) (D.moment_ae μ h)).trans ?_
  refine (condExp_sub hf hg D.info).symm.trans (ht.symm.trans ?_)
  exact (condExp_congr_ae (F.difference_ae h φ)).trans
    ((F.weighted_mem h φ).condExp (m := D.info)).coeFn_toLp.symm

theorem secant_identity {h : H} (hh : D.moment μ h = 0) (φ : H) :
    D.moment μ φ = F.weightedMoment h φ := by
  simpa only [hh, sub_zero] using F.secant_difference h φ

end AHT.Design.ConditionalDensity
