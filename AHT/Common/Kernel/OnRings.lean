import AHT.Common.Kernel.LocalMeasure
import AHT.Common.Geometry.Invariant

/-! Ring-local spectral attenuations. The first b rings are left undamped. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open Geometry ContinuousLinearMap
variable {b : ℕ} {D : Damping (CubeL2 d)} {θ : ℝ}

structure OnRings (D : Damping (CubeL2 d)) (u b : ℕ) (θ : ℝ) : Prop where
  step : 0 < u
  pos : 0 < θ
  origin : ∀ i, ∀ᵐ x ∂uniformCube d, x ∉ ringSet d u (b+i) → D.φ i x = 0
  centered : ∀ i, ∫ x, D.φ i x ∂uniformCube d = 0
  bound : ∀ i, ∀ᵐ x ∂uniformCube d,
    θ * (D.φ i x)^2 * (uniformCube d).real (ringSet d u (b+i)) ≤ 1

def vector (D : Damping (CubeL2 d)) (b j : ℕ) : CubeL2 d :=
  if b ≤ j then D.φ (j-b) else 0

def weight (D : Damping (CubeL2 d)) (b j : ℕ) (θ : ℝ) :=
  θ*(1-D.r (j-b))

namespace OnRings
variable (h : OnRings D u b θ)
include h

theorem vanishes (he : b+i ≠ j) :
    ∀ᵐ x ∂piece d u j, D.φ i x = 0 := by
  rw [piece,ae_restrict_iff' (ring_meas _ _ _)]
  filter_upwards [h.origin i] with x hx hi
  exact hx (disjoint_left.mp (ring_disjoint d u (Ne.symm he)) hi)

theorem origin_vector (j : ℕ) :
    ∀ᵐ x ∂uniformCube d, x ∉ ringSet d u j → vector D b j x = 0 := by
  unfold vector
  split
  next hh => simpa only [Nat.add_sub_of_le hh] using h.origin (j-b)
  next => filter_upwards [Lp.coeFn_zero ℝ 2 (uniformCube d)] with x hx using fun _ => hx

theorem vector_mean (j : ℕ) : ∫ x, vector D b j x ∂piece d u j = 0 := by
  rw [piece,setIntegral_eq_integral_of_ae_compl_eq_zero (h.origin_vector j),vector]
  split
  · exact h.centered _
  · rw [integral_congr_ae (Lp.coeFn_zero _ _ _)]
    simp

theorem vector_inner (j : ℕ) (f : CubeL2 d) :
    ∫ x, vector D b j x * f x ∂piece d u j = ⟪vector D b j,f⟫ := by
  rw [piece,setIntegral_eq_integral_of_ae_compl_eq_zero,L2.inner_def]
  · simp_rw [Real.inner_apply]
  · filter_upwards [h.origin_vector j] with x hx hh using by rw [hx hh,zero_mul]

theorem mean_piece (i j : ℕ) : ∫ x, D.φ i x ∂piece d u j = 0 := by
  by_cases he : b+i = j
  · subst j
    rw [piece,setIntegral_eq_integral_of_ae_compl_eq_zero (h.origin i),h.centered]
  · rw [integral_congr_ae (h.vanishes he)]
    simp

theorem kills [NeZero d] (i : ℕ) : (averages d u).starProjection (D.φ i) = 0 := by
  apply piece_eq h.step
  intro j
  filter_upwards [average_on u j (D.φ i), ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (uniformCube d))]
    with x hx hy
  rw [hx,h.mean_piece i j,mul_zero,hy]
  rfl

theorem bound_vector (j : ℕ) : ∀ᵐ x ∂piece d u j,
    weight D b j θ * vector D b j x^2 * (piece d u j).real univ ≤ 1 := by
  apply ae_restrict_of_ae
  rw [piece,measureReal_restrict_apply_univ]
  unfold vector
  split
  next hh =>
    have he := h.bound (j-b)
    rw [Nat.add_sub_of_le hh] at he
    filter_upwards [he] with x hx
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right h.pos.le (sub_le_self _ (D.pos _).le)) (sq_nonneg _))
        measureReal_nonneg) hx
  next =>
    simp

theorem balanced (j : ℕ) : Balanced (piece d u j) (piece d u j)
    (localDensity (piece d u j) (vector D b j) (weight D b j θ)) :=
  local_balanced (Lp.stronglyMeasurable _).measurable
    (((Lp.memLp _).restrict _).integrable (by norm_num)) (h.vector_mean j)
    (mul_nonneg h.pos.le (sub_nonneg.mpr (D.le _))) (h.bound_vector j)

end OnRings
end AHT.Common.Kernel
