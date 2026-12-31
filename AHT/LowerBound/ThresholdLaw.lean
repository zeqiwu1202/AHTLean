import AHT.LowerBound.ThresholdModel

/-! Probability law on (W,X,Y) formed by weighting the product reference
with the conditional density of the response. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Threshold.Setting
open Response Design Bump

variable {d J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Model d J μ} {Q : Pair L} {cD : ℝ} (F : Setting P Q cD) (θ : Fin J → ℝ)

theorem active_measurable (P : Model d J μ) : MeasurableSet (active P) :=
  (P.balanced.aux.union P.balanced.geo).union (MeasurableSet.iUnion P.balanced.first)

private def formula (p : Fin 4 → ℝ) (y : ℝ) := p 0 * (y - p 2) + p 1 * |y - p 2 - p 3|

private theorem formula_cont : Continuous (Function.uncurry formula) := by
  unfold Function.uncurry formula
  fun_prop

private def params (P : Model d J μ) (z : Model.Obs d X) : Fin 4 → ℝ :=
  ![ind (active P) z.2.1, P.G.remSlope z.1 * ind P.A.geo z.2.1, P.h₀ z.2.1, P.t z.2.1]

private theorem params_meas (P : Model d J μ) : Measurable (params P) := by
  have hx : Measurable (fun z : Model.Obs d X => z.2.1) := measurable_fst.comp measurable_snd
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact (measurable_const.indicator (active_measurable P)).comp hx
  · exact (P.G.rem_continuous.measurable.comp measurable_fst).mul
      ((measurable_const.indicator P.balanced.geo).comp hx)
  · exact P.h₀_meas.comp hx
  exact P.t_meas.comp hx

private theorem param_eq (P : Model d J μ) (z : Model.Obs d X) :
    H₀ P z.2.1 z.1 = formula (params P z) := by
  funext y
  exact congrArg (fun u => ind (active P) z.2.1 * (y - P.h₀ z.2.1) + u)
    (mul_assoc _ _ _).symm

theorem offset_meas : Measurable F.offset :=
  (measurable_const.sub ((P.G.rem_continuous.measurable.mul_const _).mul_const _)).div_const _

theorem baseline_meas (P : Model d J μ) (m : Point d → ℝ) (hm : Measurable m) :
    Measurable (fun z : Model.Obs d X =>
      density (H₀ P z.2.1 z.1) P.τ P.c (m z.1) P.B z.2.2) := by
  have hy : Measurable (fun z : Model.Obs d X => z.2.2) := measurable_snd.comp measurable_snd
  have hf (y : ℝ) : Measurable (fun z : Model.Obs d X =>
      cdf (H₀ P z.2.1 z.1) P.τ P.c (m z.1) y) := by
    simp only [param_eq]
    exact measurable_const.add (measurable_const.mul
      ((formula_cont.measurable.comp ((params_meas P).prodMk (measurable_const (a := y)))).sub
       (hm.comp measurable_fst)))
  have hd : Measurable (fun z : Model.Obs d X => deriv (H₀ P z.2.1 z.1) z.2.2) := by
    simp only [param_eq]
    exact (measurable_deriv_with_param formula_cont).comp ((params_meas P).prodMk hy)
  have hi {U : Set ℝ} (hu : MeasurableSet U) :
      Measurable (fun z : Model.Obs d X => U.indicator (1 : ℝ → ℝ) z.2.2) :=
    (measurable_const.indicator hu).comp hy
  exact (measurable_const.mul (hd.indicator
    (measurableSet_Icc (a := -P.B) (b := P.B) |>.preimage hy))).add
    (((hf _).mul (hi (U := left P.B) measurableSet_Icc)).add
      ((measurable_const.sub (hf _)).mul (hi (U := right P.B) measurableSet_Icc)))

theorem direction_meas (j : Fin J) :
    Measurable (fun z : Model.Obs d X => F.direction z.2.1 z.1 j z.2.2) := by
  have hx : Measurable (fun z : Model.Obs d X => z.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun z : Model.Obs d X => z.2.2) := measurable_snd.comp measurable_snd
  have ha := (F.measurable j).comp hx
  have hh := P.h₀_meas.comp hx
  have hi {U : Set ℝ} (hu : MeasurableSet U) :
      Measurable (fun z : Model.Obs d X => U.indicator (1 : ℝ → ℝ) z.2.2) :=
    (measurable_const.indicator hu).comp hy
  have hs : MeasurableSet {z : Model.Obs d X | z.2.2 ∈ Set.Ioc (P.h₀ z.2.1)
      (P.h₀ z.2.1 + 2 * F.a j z.2.1)} :=
    (measurableSet_lt hh hy).inter (measurableSet_le hy (hh.add (measurable_const.mul ha)))
  have hm : Measurable (fun z : Model.Obs d X =>
      (Set.Ioc (P.h₀ z.2.1) (P.h₀ z.2.1 + 2 * F.a j z.2.1)).indicator (1:ℝ → ℝ) z.2.2) := by
    convert (measurable_const (a := (1:ℝ))).indicator hs using 1
  exact (measurable_const.mul (P.G.rem_continuous.measurable.comp measurable_fst)).mul
    (hm.sub (ha.mul ((hi (U := left P.B) measurableSet_Icc).add
      (hi (U := right P.B) measurableSet_Icc))))

def pdf (z : Model.Obs d X) := F.f θ z.2.1 z.1 z.2.2

theorem pdf_meas : Measurable (F.pdf θ) :=
  (baseline_meas _ _ F.offset_meas).add
    (univ.measurable_fun_sum (fun j _ => measurable_const.mul (F.direction_meas j)))

def ref (P : Model d J μ) : Measure (Model.Obs d X) := P.G.law.prod (μ.prod volume)

open Classical in
def law (θ : Fin J → ℝ) := (ref P).withDensity
  (fun z => ENNReal.ofReal (F.pdf (if Box θ then θ else 0) z))

theorem law_eq (hθ : Box θ) :
    F.law θ = (ref P).withDensity (fun z => ENNReal.ofReal (F.pdf θ z)) := by
  simp [law,hθ]

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem pdf_nonneg (hθ : Box θ) (z : Model.Obs d X) : 0 ≤ F.pdf θ z :=
  (F.f_bounds θ z.2.1 z.1 hθ z.2.2).1

theorem pdf_fiber (hθ : Box θ) (w : Point d) :
    Integrable (fun p : X × ℝ => F.pdf θ (w,p)) (μ.prod volume) := by
  refine (integrable_prod_iff
    (((F.pdf_meas θ).comp (measurable_prodMk_left (x := w))).aestronglyMeasurable)).mpr
    ⟨Filter.Eventually.of_forall fun x => F.f_integrable θ x w, ?_⟩
  simp only [Function.comp_apply, Real.norm_eq_abs,
    pdf, abs_of_nonneg (F.f_bounds θ _ _ hθ _).1,F.integral,integrable_const]

theorem pdf_mass (hθ : Box θ) (w : Point d) :
    ∫ p, F.pdf θ (w,p) ∂μ.prod volume = 1 := by
  rw [integral_prod _ (F.pdf_fiber θ hθ w)]
  simp [pdf,F.integral]

theorem pdf_integrable (hθ : Box θ) : Integrable (F.pdf θ) (ref P) := by
  refine (integrable_prod_iff (F.pdf_meas θ).aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall (F.pdf_fiber θ hθ), ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (F.pdf_nonneg θ hθ _), F.pdf_mass θ hθ,
    integrable_const]

instance probability : IsProbabilityMeasure (F.law θ) := by
  classical
  let u := if Box θ then θ else 0
  have hu : Box u := by
    unfold u
    split
    · assumption
    exact fun _ => ⟨by simp,by simp⟩
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (F.pdf_integrable u hu)
      (Filter.Eventually.of_forall (F.pdf_nonneg u hu)),
    ref,integral_prod _ (F.pdf_integrable u hu)]
  simp [F.pdf_mass u hu]

theorem integral_law (hθ : Box θ) {g : Model.Obs d X → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ z, |g z| ≤ C) :
    (∫ z, g z ∂F.law θ) =
      ∫ w, ∫ x, ∫ y, F.f θ x w y * g (w,x,y) ∂volume ∂μ ∂P.G.law := by
  have hi := (F.pdf_integrable θ hθ).mul_bdd hg.aestronglyMeasurable
    (c := C) (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
  have he : (∫ z, g z ∂F.law θ) = ∫ z, F.pdf θ z * g z ∂ref P := by
    rw [F.law_eq θ hθ,integral_withDensity_eq_integral_toReal_smul₀
      (F.pdf_meas θ).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (F.pdf_nonneg θ hθ _),smul_eq_mul]
  rw [he,ref,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [(integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1] with w hw
  exact integral_prod _ hw

end AHT.LowerBound.Threshold.Setting
