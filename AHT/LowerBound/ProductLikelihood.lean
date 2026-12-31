import AHT.LowerBound.CoordinateMoment
import Mathlib.MeasureTheory.Integral.Pi
open ProbabilityTheory

/-! Actual joint and iid likelihoods of a one-coordinate shift. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound

theorem product_density {Z : Type*} [MeasurableSpace Z] {ρ η : Measure Z}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] {r : Z → ℝ}
    (hr : Integrable r ρ) (hn : ∀ z, 0 ≤ r z)
    (he : η = ρ.withDensity (fun z => ENNReal.ofReal (r z))) (n : ℕ) :
    Measure.pi (fun _ : Fin n => η) = (Measure.pi (fun _ : Fin n => ρ)).withDensity
      (fun z => ENNReal.ofReal (∏ i, r (z i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hi (i : Fin n) : Integrable r (ρ.restrict (s i)) := hr.restrict
  rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun _ => r) hi)
      (Filter.Eventually.of_forall fun z => prod_nonneg (fun i _ => hn (z i))),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (fun z => hn z))]
  apply prod_congr rfl
  intro i _
  rw [he, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hi i)
    (Filter.Eventually.of_forall hn)]

namespace BoundaryFamily
open Bump Response
variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : Model d J μ} (F : BoundaryFamily P)
  {g h : P.Functions} {j : Fin J} {t : ℝ}

def ratio (g : P.Functions) (j : Fin J) (t : ℝ) (z : Model.Obs d X) : ℝ :=
  1 + t * F.scoreU g j z

theorem ratio_measurable (g : P.Functions) (j : Fin J) (t : ℝ) :
    Measurable (F.ratio g j t) :=
  measurable_const.add (measurable_const.mul (F.score_measurable g j))

theorem ratio_integrable (g : P.Functions) (j : Fin J) (t : ℝ) :
    Integrable (F.ratio g j t) (P.obsLaw g) :=
  (integrable_const _).add (((F.score_mem g j).integrable (by norm_num)).const_mul _)

theorem density_identity (he : ∀ w, P.avg h.val w = P.avg g.val w + t * F.slope j w)
    (w : Point d) (x : X) (y : ℝ) :
    P.f h.val x w y = F.ratio g j t (w,x,y) * P.f g.val x w y :=
  P.likelihood x w g.property (he w) y

theorem ratio_nonneg (he : ∀ w, P.avg h.val w = P.avg g.val w + t * F.slope j w)
    (z : Model.Obs d X) : 0 ≤ F.ratio g j t z := by
  obtain ⟨w,x,y⟩ := z
  by_cases hp : 0 < P.f g.val x w y
  · apply nonneg_of_mul_nonneg_left _ hp
    rw [← F.density_identity he]
    exact (P.response_bounds h.property x w y).1
  have hl : y ∉ left P.B := fun hy =>
    hp ((P.lo_pos x w g.property).trans_eq (P.f_left g.val x w hy).symm)
  have hr : y ∉ right P.B := fun hy =>
    hp ((P.hi_pos x w g.property).trans_eq (P.f_right g.val x w hy).symm)
  simp [ratio, scoreU, Model.U, hl, hr]

theorem y_shift (he : ∀ w, P.avg h.val w = P.avg g.val w + t * F.slope j w)
    (w : Point d) (x : X) :
    P.yKernel h.val (w,x) = (P.yKernel g.val (w,x)).withDensity
      (fun y => ENNReal.ofReal (F.ratio g j t (w,x,y))) := by
  have hr : Measurable (fun y => ENNReal.ofReal (F.ratio g j t (w,x,y))) :=
    (F.ratio_measurable g j t).ennreal_ofReal.comp
      (measurable_prodMk_left.comp measurable_prodMk_left)
  have hf := (P.response_probability g.val x w).1.aemeasurable.ennreal_ofReal
  rw [P.yKernel_apply h.property, P.yKernel_apply g.property,
    ← withDensity_mul₀ hf hr.aemeasurable]
  congr 1
  funext y
  rw [F.density_identity he, ENNReal.ofReal_mul (F.ratio_nonneg he _), mul_comm]
  rfl

theorem joint_shift (he : ∀ w, P.avg h.val w = P.avg g.val w + t * F.slope j w) :
    P.obsLaw h = (P.obsLaw g).withDensity (fun z => ENNReal.ofReal (F.ratio g j t z)) := by
  haveI := P.conditional_markov g.property
  haveI := P.conditional_markov h.property
  haveI := P.yKernel_markov g.property
  haveI := P.yKernel_markov h.property
  ext U hU
  let r := fun z => ENNReal.ofReal (F.ratio g j t z)
  have hr : Measurable r := (F.ratio_measurable g j t).ennreal_ofReal
  unfold Model.obsLaw Model.joint
  rw [Measure.compProd_apply hU, withDensity_apply _ hU,
    ← lintegral_indicator hU r, Measure.lintegral_compProd (hr.indicator hU)]
  apply lintegral_congr
  intro w
  have hw := hU.preimage (measurable_prodMk_left (x := w))
  unfold Model.conditional
  rw [Kernel.compProd_apply hw, Kernel.lintegral_compProd _ _ _ (f := fun b => U.indicator r (w,b))
    ((hr.indicator hU).comp (measurable_prodMk_left (x := w)))]
  apply lintegral_congr
  intro x
  have hx := hw.preimage (measurable_prodMk_left (x := x))
  rw [F.y_shift he, withDensity_apply _ hx, ← lintegral_indicator hx]
  apply lintegral_congr
  intro y
  by_cases hy : (w,x,y) ∈ U
  · simp [hy, r]
  simp [hy, r]

theorem iid_shift (he : ∀ w, P.avg h.val w = P.avg g.val w + t * F.slope j w) (n : ℕ) :
    Measure.pi (fun _ : Fin n => P.obsLaw h) =
      (Measure.pi (fun _ : Fin n => P.obsLaw g)).withDensity
        (fun z => ENNReal.ofReal (∏ i, F.ratio g j t (z i))) :=
  product_density (F.ratio_integrable g j t) (F.ratio_nonneg he) (F.joint_shift he) n

theorem iid_rnDeriv {θ φ : Fin J → ℝ} {s s' : ℝ}
    (hh : F.Trace θ s h.val) (hg : F.Trace φ s' g.val)
    (hj : θ j - φ j = t) (hk : ∀ i, i ≠ j → θ i = φ i) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => P.obsLaw h)).rnDeriv
      (Measure.pi (fun _ : Fin n => P.obsLaw g)) =ᵐ[Measure.pi (fun _ : Fin n => P.obsLaw g)]
        fun z => ENNReal.ofReal (∏ i, (1 + t * F.scoreU g j (z i))) := by
  rw [F.iid_shift (F.affine_update hh hg hj hk)]
  apply Measure.rnDeriv_withDensity
  exact (univ.measurable_fun_prod
    (fun i _ => (F.ratio_measurable g j t).comp (measurable_pi_apply i))).ennreal_ofReal

end BoundaryFamily
end AHT.LowerBound
