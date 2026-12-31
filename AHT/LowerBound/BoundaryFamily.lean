import AHT.LowerBound.Identification

/-! Boundary and paired-sign lower bounds. Compare both structural functions at the same
coefficient vector. The shift parameter s is zero or one in the paper. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Response Design

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : Model d J μ}

/-- Inputs for the structural profile calculation, expressed against the
normalized structural reference measure μ. -/
structure BoundaryFamily (P : Model d J μ) where
  b : Fin J → X → ℝ
  aux : X → ℝ
  δ : ℝ
  Δ : ℝ
  δ_pos : 0 < δ
  Δ_pos : 0 < Δ
  Δ_le : Δ ≤ 1
  /-- Constant offset of the affine observation law, 3 in A.3 and 0 in A.4. -/
  baseline : ℝ := 3
  positive : ∀ j x, x ∈ P.A.E₁ j → 0 ≤ b j x
  height : ∀ j x, x ∈ P.A.E₁ j → 4*δ*b j x ≤ P.K
  mass : ∀ j, ∫ x in P.A.E₁ j, b j x ∂μ = 1 / (P.V * J)
  aux_mass : ∫ x in P.A.aux, aux x ∂μ = 1/P.V
  displacement : ∫ x in P.A.geo, |P.t x| ∂μ = δ*Δ/P.V
  cap : ∀ x ∈ P.A.geo, |P.t x| ≤ P.M

namespace BoundaryFamily
variable (F : BoundaryFamily P) (θ : Fin J → ℝ) (s : ℝ)

def mean (θ : Fin J → ℝ) : ℝ := (∑ j, θ j) / J

def adjust := F.δ * (F.baseline - mean θ - s * F.Δ) - P.V * s * ∫ x in P.A.geo, P.t x ∂μ

/-- Values of the structural solution only on the regions entering the law. -/
structure Trace (h : X → ℝ) : Prop where
  candidate : P.Candidate h
  shift : s ∈ Set.Icc (0:ℝ) 1
  box : ∀ j, -s * F.Δ ≤ θ j ∧ θ j ≤ 1
  on_first : ∀ j x, x ∈ P.A.E₁ j → h x - P.h₀ x = F.δ * (θ j + s * F.Δ) * F.b j x
  on_aux : ∀ x ∈ P.A.aux, h x - P.h₀ x = F.adjust θ s * F.aux x
  on_geo : ∀ x ∈ P.A.geo, h x - P.h₀ x = s * P.t x

variable {θ s} {h : X → ℝ}

theorem shifted (hh : F.Trace θ s h) (j : Fin J) :
    0 ≤ θ j + s * F.Δ ∧ θ j + s * F.Δ ≤ 2 := by
  obtain ⟨hl,hu⟩ := hh.box j
  constructor <;> linarith [mul_le_mul_of_nonneg_right hh.shift.2 F.Δ_pos.le, F.Δ_le]

theorem first_clip (hh : F.Trace θ s h) (j : Fin J) (x : X) (hx : x ∈ P.A.E₁ j) :
    clipped 0 P.K (h x - P.h₀ x) = F.δ * (θ j + s * F.Δ) * F.b j x := by
  obtain ⟨ha,hb⟩ := F.shifted hh j
  have hc := F.positive j x hx
  have hp := mul_nonneg (mul_nonneg F.δ_pos.le ha) hc
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb F.δ_pos.le) hc
  rw [clipped, hh.on_first j x hx, sub_zero, max_eq_left hp, min_eq_left]
  linarith [F.height j x hx, mul_nonneg F.δ_pos.le hc]

theorem local_coeff (hh : F.Trace θ s h) (j : Fin J) :
    (P.coeff h).a j = F.δ * (θ j + s * F.Δ) / (P.V * J) := by
  change (∫ x, (P.A.E₁ j).indicator (fun u => clipped 0 P.K (h u - P.h₀ u)) x ∂μ) = _
  rw [integral_indicator (P.balanced.first j), setIntegral_congr_fun (P.balanced.first j)
    (g := fun x => F.δ * (θ j + s * F.Δ) * F.b j x) (fun x hx => F.first_clip hh j x hx),
    integral_const_mul, F.mass]
  ring

theorem cap_eval (hh : F.Trace θ s h) (x : X) (hx : x ∈ P.A.geo) :
    |h x - P.h₀ x - P.t x| = (1-s) * |P.t x| ∧ (1-s) * |P.t x| ≤ P.M := by
  constructor
  · rw [hh.on_geo x hx, show s * P.t x - P.t x = -((1-s)*P.t x) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hh.shift.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hh.shift.1])).trans (F.cap x hx)

theorem cap_coeff (hh : F.Trace θ s h) : (P.coeff h).cap = (1-s) * (F.δ * F.Δ / P.V) := by
  change (∫ x, P.A.geo.indicator (fun u => Response.cap (P.t u) P.M (h u - P.h₀ u)) x ∂μ) = _
  have he : Set.EqOn (fun u => Response.cap (P.t u) P.M (h u - P.h₀ u))
      (fun x => (1-s)*|P.t x|) P.A.geo := by
    intro x hx
    dsimp only
    rw [Response.cap, (F.cap_eval hh x hx).1, min_eq_left (F.cap_eval hh x hx).2]
  rw [integral_indicator P.balanced.geo, setIntegral_congr_fun P.balanced.geo he,
    integral_const_mul, F.displacement]

theorem rem_coeff (hh : F.Trace θ s h) : (P.coeff h).rem = 0 := by
  change (∫ x, P.A.geo.indicator (fun u => excess (P.t u) P.M (h u - P.h₀ u)) x ∂μ) = _
  have he : Set.EqOn (fun u => excess (P.t u) P.M (h u - P.h₀ u)) (fun _ => 0) P.A.geo := by
    intro x hx
    dsimp only
    rw [excess, (F.cap_eval hh x hx).1, max_eq_right (sub_nonpos.mpr (F.cap_eval hh x hx).2)]
  rw [integral_indicator P.balanced.geo, setIntegral_congr_fun P.balanced.geo he, integral_zero]

variable [IsProbabilityMeasure μ]

theorem offset_coeff (hh : F.Trace θ s h) :
    (P.coeff h).offset = F.δ * (F.baseline - mean θ - s * F.Δ) / P.V := by
  have hi := (P.coef_integrable hh.candidate).offset
  change Integrable ((P.A.aux ∪ P.A.geo).indicator (fun x => h x - P.h₀ x)) μ at hi
  have hu := (integrable_indicator_iff (P.balanced.aux.union P.balanced.geo)).mp hi
  change (∫ x, (P.A.aux ∪ P.A.geo).indicator (fun x => h x - P.h₀ x) x ∂μ) = _
  rw [integral_indicator (P.balanced.aux.union P.balanced.geo),
    setIntegral_union P.A.separate P.balanced.geo
      (hu.mono_set Set.subset_union_left) (hu.mono_set Set.subset_union_right),
    setIntegral_congr_fun P.balanced.aux (g := fun x => F.adjust θ s * F.aux x)
      (fun x hx => hh.on_aux x hx),
    setIntegral_congr_fun P.balanced.geo (g := fun x => s * P.t x)
      (fun x hx => hh.on_geo x hx), integral_const_mul, integral_const_mul, F.aux_mass]
  have hv := P.V₀
  unfold adjust
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
theorem sum_coeff (hh : F.Trace θ s h) :
    (∑ j, (P.coeff h).a j) = F.δ * (mean θ + s * F.Δ) / P.V := by
  simp only [F.local_coeff hh, ← sum_div, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hv := P.V₀
  have hj : (0 : ℝ) < J := by exact_mod_cast P.G.count
  unfold mean
  field_simp

omit [IsProbabilityMeasure μ] in
theorem centered_coeff (hh : F.Trace θ s h) (j : Fin J) :
    J * (P.coeff h).a j - ∑ k, (P.coeff h).a k = F.δ * (θ j - mean θ) / P.V := by
  rw [F.sum_coeff hh, F.local_coeff hh]
  have hv := P.V₀
  have hj : (0 : ℝ) < J := by exact_mod_cast P.G.count
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
theorem signed_coeff (hh : F.Trace θ s h) (j : Fin J) :
    J * (P.coeff h).a j + (P.coeff h).cap = F.δ * (θ j + F.Δ) / P.V := by
  rw [F.cap_coeff hh, F.local_coeff hh]
  have hv := P.V₀
  have hj : (0 : ℝ) < J := by exact_mod_cast P.G.count
  field_simp
  ring

theorem affine (hh : F.Trace θ s h) (w : Bump.Point d) :
    P.avg h w = F.baseline * F.δ / P.V +
      P.ν * F.δ / (2 * P.V) * (∑ j, (θ j - mean θ) * P.G.b j w) +
      (c₀ P.G.bound * P.ν * F.δ / (√J * P.V)) *
        ∑ j, (θ j + F.Δ) * P.G.u (some j) w := by
  rw [P.avg_eq hh.candidate, Grid.evaluate_eq, Fintype.sum_option]
  have he : (∑ j, (P.coeff h).a j) + (P.coeff h).offset = F.baseline*F.δ/P.V := by
    rw [F.sum_coeff hh, F.offset_coeff hh]
    ring
  rw [he]
  simp only [Separation.oddCoeff, F.rem_coeff hh, mul_zero, zero_mul, zero_add,
    F.centered_coeff hh, F.signed_coeff hh, mul_sum]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i _
    ring
  apply sum_congr rfl
  intro i _
  ring

/-- Equality of the single-observation probability measures implies equality
of all finite iid products, including when the two traces use different shifts. -/
theorem same_law {s' : ℝ} {h' : X → ℝ} (hh : F.Trace θ s h) (hh' : F.Trace θ s' h') :
    P.joint h = P.joint h' := by
  have he : P.avg h = P.avg h' :=
    funext (fun w => (F.affine hh w).trans (F.affine hh' w).symm)
  have hf : P.f h = P.f h' := by unfold Model.f; rw [he]
  unfold Model.joint Model.conditional Model.yKernel
  rw [hf]

theorem same_product {s' : ℝ} {h' : X → ℝ} (hh : F.Trace θ s h)
    (hh' : F.Trace θ s' h') (n : ℕ) :
    Measure.pi (fun _ : Fin n => P.joint h) = Measure.pi (fun _ : Fin n => P.joint h') := by
  rw [F.same_law hh hh']


theorem separated (hh : F.Trace θ 1 h) (C : Classes P.Functions)
    {cD : ℝ} (hD : 0 ≤ cD)
    (geo : ∀ φ ∈ C.restricted, cD * F.Δ * F.δ ≤ P.V *
      ∫ x in P.A.geo, |φ.val x - P.h₀ x - P.t x| ∂μ)
    (S : Finset (Fin J)) (hs : (J:ℝ)/4 ≤ S.card)
    (hz : ∀ j ∈ S, θ j = -F.Δ) :
    P.c * c₀ P.G.bound * cD / (P.V * √8) * P.ν * F.Δ * F.δ ≤
      C.separation (P.core.moment (P.obsLaw ⟨h, hh.candidate⟩)) := by
  have hgeo (x : X) (hx : x ∈ P.A.geo) : h x = P.h₀ x + P.t x := by
    linarith [hh.on_geo x hx]
  have hz' (j : Fin J) (hj : j ∈ S) (x : X) (hx : x ∈ P.A.E₁ j) : h x ≤ P.h₀ x := by
    have he := hh.on_first j x hx
    rw [hz j hj, one_mul, neg_add_cancel, mul_zero, zero_mul] at he
    linarith
  exact P.alternative C ⟨h, hh.candidate⟩
    (mul_nonneg (mul_nonneg hD F.Δ_pos.le) F.δ_pos.le) geo hgeo S hs hz'

end BoundaryFamily
end AHT.LowerBound
