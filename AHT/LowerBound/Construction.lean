import AHT.LowerBound.Structural
import AHT.LowerBound.ThresholdTrace
import AHT.LowerBound.BoundaryLimit

/-! At each resolution one rectangle, two tilings and fixed baseline data
supply the entire response model. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d m J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} {Q : Rectangle μ U} {B τ : ℝ}

structure Baseline (Q : Rectangle μ U) (B τ : ℝ) where
  level : τ ∈ Set.Ioo (0:ℝ) 1
  bound : 0 < B
  h : Candidates X B
  v : X → ℝ
  measurable : Measurable v
  T : ℝ
  nonneg : 0 ≤ T
  bounded : ∀ x, |v x| ≤ T
  support : ∀ x, x ∉ Q.geo → v x = 0
  mass : ∫ x in Q.geo, |v x| ∂μ = 1/Q.V

structure Scales where
  δ : ℝ
  Δ : ℝ
  ν : ℝ
  amplitude : δ ∈ Set.Ioc (0:ℝ) 1
  shift : Δ ∈ Set.Ioc (0:ℝ) 1
  attenuation : ν ∈ Set.Ioc (0:ℝ) (1/4)

namespace Scales
variable (r : Scales)
theorem pos : 0 < r.δ * r.Δ := mul_pos r.amplitude.1 r.shift.1
theorem le : r.δ * r.Δ ≤ r.δ := mul_le_of_le_one_right r.amplitude.1.le r.shift.2
end Scales

namespace Baseline
variable (H : Baseline Q B τ) (T : Tiling U J) (G : Grid d J) (r : Scales)

def model : Model d J μ where
  G := G
  A := Q.placement T
  balanced := Q.balanced T
  ν := r.ν
  ν₀ := r.attenuation.1
  ν₁ := r.attenuation.2
  B := B
  B₀ := H.bound
  T := H.T
  T₀ := H.nonneg
  M := r.δ * r.Δ * H.T
  M₀ := mul_nonneg r.pos.le H.nonneg
  K := 4*r.δ * Q.height T
  K₀ := mul_nonneg (mul_nonneg (by norm_num) r.amplitude.1.le) (Q.height_pos T).le
  maxK := 4 * Q.height T
  K₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by norm_num) r.amplitude.2) (Q.height_pos T).le
  h₀ := H.h.val
  h₀_meas := H.h.property.1
  h₀_bdd := H.h.property.2
  t x := r.δ * r.Δ * H.v x
  t_meas := measurable_const.mul H.measurable
  t_bdd x := by
    rw [abs_mul,abs_of_pos r.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (r.le.trans r.amplitude.2)).trans (H.bounded x)
  V := Q.V
  V₀ := Q.vol
  τ := τ
  τ₀ := H.level.1
  τ₁ := H.level.2

theorem displacement :
    ∫ x in Q.geo, |(H.model T G r).t x| ∂μ = r.δ*r.Δ/Q.V := by
  change (∫ x in Q.geo, |r.δ*r.Δ*H.v x| ∂μ) = _
  simp only [abs_mul,abs_of_pos r.pos,integral_const_mul,H.mass,mul_one_div]

theorem smoothness_scale :
    (H.model T G r).K + (H.model T G r).M ≤ (4 * Q.height T + H.T) * r.δ := by
  change 4*r.δ * Q.height T + r.δ * r.Δ * H.T ≤ _
  linarith [mul_le_mul_of_nonneg_right r.le H.nonneg]

def family (b : ℝ) : BoundaryFamily (H.model T G r) where
  b := Q.localBump T
  aux := Q.auxBump T
  δ := r.δ
  Δ := r.Δ
  δ_pos := r.amplitude.1
  Δ_pos := r.shift.1
  Δ_le := r.shift.2
  baseline := b
  positive j x _ := (Q.bump_bounds T j x).1
  height j x _ := mul_le_mul_of_nonneg_left (Q.bump_bounds T j x).2
    (mul_nonneg (by norm_num) r.amplitude.1.le)
  mass := Q.bump_mass T
  aux_mass := Q.aux_mass T
  displacement := H.displacement T G r
  cap x _ := by
    change |r.δ * r.Δ * H.v x| ≤ r.δ * r.Δ * H.T
    rw [abs_mul,abs_of_pos r.pos]
    exact mul_le_mul_of_nonneg_left (H.bounded x) r.pos.le

def auxiliary : Threshold.Auxiliary (H.model T G r) where
  b := Q.auxBump T
  support _ hx := Q.aux_outside T hx
  mass := (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => Q.aux_outside T hx)).symm.trans (Q.aux_mass T)

def setting {cD : ℝ} (W : Threshold.Pair L) (hΔ : r.Δ = W.Δ/4)
    (hD : cD ∈ Set.Ioc (0:ℝ) 1)
    (hC : 5 * r.δ / Q.V ≤ (H.model T G r).C)
    (hB : ∀ x, H.h.val x + 2 * (r.δ * Q.height T) ≤ B) :
    Threshold.Setting (H.model T G r) W cD where
  δ := r.δ
  pos := r.amplitude.1
  small := hC
  cpos := hD.1
  cone := hD.2
  a j x := r.δ * Q.localBump T j x
  measurable j := measurable_const.mul (Q.bump_meas T j)
  nonneg j x := mul_nonneg r.amplitude.1.le (Q.bump_bounds T j x).1
  support j _ hx := by rw [Q.bump_outside T j hx,mul_zero]
  height j x := (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Q.bump_bounds T j x).2 r.amplitude.1.le)
    (by norm_num : (0:ℝ) ≤ 2))).trans (hB x)
  mass j := by
    have he := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ)
      (fun _ hx => Q.bump_outside T j hx)
    rw [integral_const_mul,← he,Q.bump_mass, mul_one_div]
    rfl
  displacement := by
    refine (H.displacement T G r).trans ?_
    change r.δ*r.Δ/Q.V = r.δ * W.Δ/(4*Q.V)
    rw [hΔ]
    ring

end Baseline
end AHT.LowerBound
