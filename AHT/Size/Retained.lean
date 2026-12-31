import AHT.Size.ThresholdSize
import AHT.Power.Dictionary

/-! # Lemma B.5 on the actual whitened dictionary used for size -/

open MeasureTheory Real Filter ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {n i k j : ℕ} {r : Row H X W Z n} {g : Grid} {B C : ℝ}

def adjointRows (A : Coords k →L[ℝ] Coords j) (ha : A.comp (adjoint A) = ContinuousLinearMap.id ℝ _) :
    Coords j →ₗᵢ[ℝ] Coords k where
  toLinearMap := (adjoint A).toLinearMap
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖adjoint A v‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, adjoint_inner_right, ← comp_apply, ha, id_apply,
      real_inner_self_eq_norm_sq]

namespace Row.Valid

def dictionary (a : r.Valid g i B C) (hk : 1 ≤ (r.slot i).K) :
    Power.Dictionary r.D r.P (r.slot i).K (r.slot i).G where
  b := (r.slot i).z
  meas := (r.slot i).meas.stronglyMeasurable
  bound := by
    intro w
    exact (a.bounded w).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (a.bounded w))
      (Real.one_le_sqrt.mpr (by exact_mod_cast hk)))
  gram := by
    intro u v
    have hh := a.basis (EuclideanSpace.single u 1) (EuclideanSpace.single v 1)
    simpa [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm] using hh

theorem coordinates (a : r.Valid g i B C) (hk : 1 ≤ (r.slot i).K) (h : H) :
    ‖(LinearMap.range ((a.dictionary hk).isometry.comp (adjointRows _ a.rows)).toLinearMap).starProjection
      (r.D.moment r.P h)‖ = ‖(r.slot i).A (r.mu i h)‖ := by
  refine Power.coordinate_norm ((a.dictionary hk).isometry.comp (adjointRows _ a.rows)) ?_
  intro v
  change _ = ⟪(a.dictionary hk).isometry (adjoint (r.slot i).A v), r.D.moment r.P h⟫
  rw [← adjoint_inner_left, mu, ← a.whitened.projection, Power.Dictionary.dual]
  simp only [dictionary, mul_comm]

/-- R synthesizes the first l retained W-sieve directions in the K-dimensional
whitened dictionary. Only that retained subspace needs an approximation bound. -/
def Retained (a : r.Valid g i B C) (T : Set H) (b c E w : ℝ) : Prop :=
  ∃ (hk : 1 ≤ (r.slot i).K) (l : ℕ) (R : Coords l →ₗ[ℝ] Coords (r.slot i).K),
    b * (g.law n i).s ^ 2 ≤ l ∧
    (∀ x, adjoint (r.slot i).A ((r.slot i).A (R x)) = R x) ∧
    ∀ h ∈ T, c * ‖r.D.moment r.P h‖ - E * (l:ℝ)^(-w) ≤
      ‖(LinearMap.range ((a.dictionary hk).synthesis.comp R)).starProjection (r.D.moment r.P h)‖

theorem bridge (a : r.Valid g i B C) {T : Set H} {b c E w : ℝ}
    (hb : 0 < b) (he : 0 ≤ E) (hw : 0 < w) (h : a.Retained T b c E w) :
    ∀ f ∈ T, c * ‖r.D.moment r.P f‖ ≤ ‖(r.slot i).A (r.mu i f)‖ +
      E * b^(-w) * ((g.law n i).s ^ 2)^(-w) := by
  obtain ⟨hk,l,R,hl,hr,hm⟩ := h
  intro f hf
  have hi := Bridge.synthesis_inclusion (a.dictionary hk).synthesis R
    (r.slot i).A.toLinearMap (adjointRows _ a.rows).toLinearMap hr
  have hh := (hm f hf).trans (Bridge.projection_mono hi _)
  have hz := (g.law n i).spos
  have hx := mul_le_mul_of_nonneg_left (Bridge.retained_error hb (pow_pos hz _) hw hl) he
  rw [← a.coordinates hk, mul_assoc, ← sub_le_iff_le_add]
  exact (sub_le_sub_left hx _).trans hh

end Row.Valid
end AHT.Size
