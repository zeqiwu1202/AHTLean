import AHT.LowerBound.Model

/-! Separation for the concrete conditional moment, given the geometric
assumption and a structural solution with a quarter of inactive cells. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Model
open Response Design

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} (P : Model d J μ)

theorem local_nonneg (φ : X → ℝ) (j : Fin J) : 0 ≤ (P.coeff φ).a j := by
  apply integral_nonneg
  intro x
  by_cases hx : x ∈ P.A.E₁ j
  · simp only [Grid.pointCoeff, Set.indicator_of_mem hx, clipped, Pi.zero_apply]
    exact le_min (le_max_right _ _) P.K₀
  simp [Grid.pointCoeff, hx]

theorem cap_nonneg (φ : X → ℝ) : 0 ≤ (P.coeff φ).cap := by
  apply integral_nonneg
  intro x
  by_cases hx : x ∈ P.A.geo
  · simp only [Grid.pointCoeff, Set.indicator_of_mem hx, cap, Pi.zero_apply]
    exact le_min (abs_nonneg _) P.M₀
  simp [Grid.pointCoeff, hx]

theorem local_zero {h : X → ℝ} {j : Fin J}
    (hj : ∀ x ∈ P.A.E₁ j, h x ≤ P.h₀ x) : (P.coeff h).a j = 0 := by
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ P.A.E₁ j
  · simp only [Grid.pointCoeff, Set.indicator_of_mem hx, clipped, sub_zero,
      max_eq_right (sub_nonpos.mpr (hj x hx)), min_eq_left P.K₀, Pi.zero_apply]
  simp [Grid.pointCoeff, hx]

theorem geo_zero {h : X → ℝ} (hh : ∀ x ∈ P.A.geo, h x = P.h₀ x + P.t x) :
    (P.coeff h).cap = 0 ∧ (P.coeff h).rem = 0 := by
  constructor <;> apply integral_eq_zero_of_ae <;> apply Filter.Eventually.of_forall <;>
    intro x <;> by_cases hx : x ∈ P.A.geo
  · simp [Grid.pointCoeff, hx, cap, hh x hx, min_eq_left P.M₀]
  · simp [Grid.pointCoeff, hx]
  · simp [Grid.pointCoeff, hx, excess, hh x hx, max_eq_right (neg_nonpos.mpr P.M₀)]
  · simp [Grid.pointCoeff, hx]

variable [IsProbabilityMeasure μ] {h φ : X → ℝ}

theorem coef_integrable (hφ : P.Candidate φ) :
    Grid.IntegrableCoeff μ
      (Grid.pointCoeff P.A (fun x => φ x - P.h₀ x) P.t P.K P.M) := by
  have hi {f : X → ℝ} {B : ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ B) :
      Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  exact Grid.integrableCoeff_of_measurable P.A
    ((hi hφ.1 hφ.2).sub (hi P.h₀_meas P.h₀_bdd)) (hi P.t_meas P.t_bdd)
    P.balanced.first P.balanced.aux P.balanced.geo

theorem cap_plus_rem (hφ : P.Candidate φ) :
    (P.coeff φ).cap + (P.coeff φ).rem =
      ∫ x in P.A.geo, |φ x - P.h₀ x - P.t x| ∂μ := by
  have hc := P.coef_integrable hφ
  unfold coeff Grid.integrateCoeff
  rw [← integral_add hc.cap hc.rem, ← integral_indicator P.balanced.geo]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ P.A.geo
  · simp only [Grid.pointCoeff, Set.indicator_of_mem hx, Separation.cap_add_rem]
  simp [Grid.pointCoeff, hx]

theorem norm_eq (hh : P.Candidate h) (hφ : P.Candidate φ) :
    ‖P.momentVector h φ‖ = (eLpNorm (P.moment h φ) 2 P.G.law).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (P.momentVector_rep hh hφ)]

/-- Separation under the normalized reference measure on X.
Multiplying its geometric integral by V recovers Lebesgue normalization. -/
theorem distance {I : Type*} [Nonempty I] (φ : I → X → ℝ) (hh : P.Candidate h)
    (hφ : ∀ i, P.Candidate (φ i)) {cD Δ δ : ℝ} (hD : 0 ≤ cD * Δ * δ)
    (geo : ∀ i, cD * Δ * δ ≤ P.V *
      ∫ x in P.A.geo, |φ i x - P.h₀ x - P.t x| ∂μ)
    (hgeo : ∀ x ∈ P.A.geo, h x = P.h₀ x + P.t x)
    (S : Finset (Fin J)) (hs : (J:ℝ)/4 ≤ S.card)
    (hz : ∀ j ∈ S, ∀ x ∈ P.A.E₁ j, h x ≤ P.h₀ x) :
    P.c * c₀ P.G.bound * cD / (P.V * √8) * P.ν * Δ * δ ≤
      ⨅ i, (eLpNorm (P.moment h (φ i)) 2 P.G.law).toReal := by
  obtain ⟨hcap,hrem⟩ := P.geo_zero hgeo
  have hz' (j : Fin J) (hj : j ∈ S) := P.local_zero (hz j hj)
  apply le_ciInf
  intro i
  have hgeom : (cD * Δ * δ)/P.V ≤ (P.coeff (φ i)).cap + (P.coeff (φ i)).rem := by
    rw [P.cap_plus_rem (hφ i), div_le_iff₀ P.V₀, mul_comm _ P.V]
    exact geo i
  have hl := Separation.separation P.G.profiles P.G.count (c₀_pos P.G.bound).le
    P.ν₀.le (by linarith [P.ν₁]) (div_nonneg hD P.V₀.le) hgeom
    (P.local_nonneg _) (P.cap_nonneg _) hcap hrem S hs hz'
  rw [← P.norm_eq hh (hφ i), momentVector, norm_smul, Real.norm_eq_abs, abs_of_pos P.c_pos]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl P.c_pos.le)
  ring

end AHT.LowerBound.Model
