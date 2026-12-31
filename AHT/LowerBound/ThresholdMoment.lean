import AHT.LowerBound.ThresholdLikelihood

/-! The conditional score equals a constant plus a multiple of the single
fixed odd instrument profile. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Threshold.Setting
open Bump Design Response

variable {d J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Model d J μ} {Q : Pair L} {cD : ℝ} (F : Setting P Q cD) (θ : Fin J → ℝ)
    (φ : P.Functions)

def constantTerm := ∫ x in active P, φ.val x - P.h₀ x ∂μ

def geometricTerm := ∫ x in P.A.geo, |φ.val x - P.h₀ x - P.t x| ∂μ

def clippedTerm (j : Fin J) := ∫ x, clip (P.h₀ x) (F.a j x) (φ.val x) ∂μ

def coefficient := (∑ j, θ j * F.clippedTerm φ j) + geometricTerm φ + F.δ * Q.center cD / P.V

def intercept := P.c * (constantTerm φ - 4 * F.δ / P.V)

def slope := P.c * c₀ P.G.bound * F.coefficient θ φ

def moment (w : Point d) := F.intercept φ + F.slope θ φ * P.G.u none w

theorem clip_integrable (j : Fin J) :
    Integrable (fun x => clip (P.h₀ x) (F.a j x) (φ.val x)) μ := by
  have hm : Measurable (fun x => clip (P.h₀ x) (F.a j x) (φ.val x)) :=
    (((φ.property.1.sub P.h₀_meas).max measurable_const).min
      (measurable_const.mul (F.measurable j))).sub (F.measurable j)
  exact (F.a_integrable j).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs]
      exact clip_abs (F.nonneg _ _) _ _))

theorem clip_bound (j : Fin J) : |F.clippedTerm φ j| ≤ F.δ / (P.V * J) := by
  rw [clippedTerm,← F.mass j]
  exact abs_integral_le_integral_abs.trans (integral_mono (F.clip_integrable φ j).abs
    (F.a_integrable j) (fun x => clip_abs (F.nonneg j x) _ _))

theorem y_mean (w : Point d) (x : X) :
    ∫ y, F.f θ x w y * P.core.score φ (w,x,y) =
      P.c * (F.H θ x w (φ.val x) - F.offset w) := by
  have hs (y : ℝ) : F.f θ x w y * P.core.score φ (w,x,y) =
      (Set.Iic (φ.val x)).indicator (F.f θ x w) y - F.f θ x w y * P.τ := by
    have he : P.core.score φ (w,x,y) = (Set.Iic (φ.val x)).indicator 1 y - P.τ := by
      by_cases hy : y ≤ φ.val x <;> simp [AHT.Design.score, AHT.Design.below, Model.core, hy]
    rw [he,mul_sub]
    by_cases hy : y ≤ φ.val x <;> simp [hy]
  simp only [hs]
  have hi := F.f_integrable θ x w
  rw [integral_sub (hi.indicator measurableSet_Iic) (hi.mul_const _),
    integral_indicator measurableSet_Iic,integral_mul_const,F.integral,F.cdf_eq θ x w
      (φ.property.2 x), cdf]
  ring

variable [IsProbabilityMeasure μ]

theorem diff_integrable : Integrable (fun x => φ.val x - P.h₀ x) μ :=
  Integrable.of_bound (φ.property.1.sub P.h₀_meas).aestronglyMeasurable (2*P.B)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [φ.property.2 x, P.h₀_bdd x]))

theorem displacement_integrable (P : Model d J μ) : Integrable P.t μ :=
  Integrable.of_bound P.t_meas.aestronglyMeasurable P.T
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact P.t_bdd x)

private theorem ind_mul {Y : Type*} (U : Set Y) (g : Y → ℝ) (x : Y) :
    ind U x * g x = U.indicator g x := by by_cases h : x ∈ U <;> simp [ind,h]

theorem H₀_integral (w : Point d) : Integrable (fun x => H₀ P x w (φ.val x)) μ ∧
    ∫ x, H₀ P x w (φ.val x) ∂μ = constantTerm φ + P.G.remSlope w * geometricTerm φ := by
  let a := fun x => φ.val x - P.h₀ x
  let b := fun x => |φ.val x - P.h₀ x - P.t x|
  have ha := (diff_integrable φ).indicator (active_measurable P)
  have hb : Integrable (P.A.geo.indicator b) μ :=
    ((diff_integrable φ).sub (displacement_integrable P)).abs.indicator P.balanced.geo
  have he (x : X) : H₀ P x w (φ.val x) = (active P).indicator a x +
      P.G.remSlope w * P.A.geo.indicator b x := by
    rw [H₀,← ind_mul,← ind_mul]
  simp only [he]
  refine ⟨ha.add (hb.const_mul _), ?_⟩
  rw [integral_add ha (hb.const_mul _),integral_const_mul,
    integral_indicator (active_measurable P),integral_indicator P.balanced.geo]
  rfl

theorem conditional (w : Point d) :
    ∫ x, ∫ y, F.f θ x w y * P.core.score φ (w,x,y) ∂volume ∂μ = F.moment θ φ w := by
  have hi (j : Fin J) (_ : j ∈ univ) := (F.clip_integrable φ j).const_mul (θ j)
  have hs := (integrable_finsetSum _ hi).const_mul (P.G.remSlope w)
  have hb := H₀_integral φ w
  have hm : Integrable (fun x => F.H θ x w (φ.val x)) μ := hb.1.add hs
  simp only [F.y_mean θ φ]
  rw [integral_const_mul, integral_sub hm (integrable_const _)]
  unfold H
  rw [integral_add hb.1 hs, hb.2, integral_const_mul, integral_finsetSum _ hi]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold moment intercept slope coefficient clippedTerm offset Grid.remSlope
  ring

omit [IsProbabilityMeasure μ] in
theorem moment_mem : MemLp (F.moment θ φ) 2 P.G.law :=
  (memLp_const (μ := P.G.law) (p := 2) (F.intercept φ)).add
    ((P.G.u_mem none).const_mul (F.slope θ φ))

omit [IsProbabilityMeasure μ] in
theorem moment_meas : Measurable (F.moment θ φ) :=
  measurable_const.add (measurable_const.mul (P.G.u_continuous none).measurable)

end AHT.LowerBound.Threshold.Setting
