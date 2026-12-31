import AHT.Common.Approximation.AffineEnergy

/-! A fixed rectangular support and the affine map to the unit cube.
Dominating constants concern densities relative to volume in the
original coordinates. -/
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Examples FourierSpace FourierTransform
noncomputable section

namespace AHT.Common.Approximation
variable {d : ℕ}

theorem restriction_exists (G : Coeff d) : ∃ f : CubeL2 d, Represents G f := by
  let H := (𝓕 G : Coeff d)
  have hm : MemLp (⇑H ∘ reflect d) 2 (uniformCube d) :=
    ((Lp.memLp H).comp_measurePreserving (preserving d)).mono_measure Measure.restrict_le_self
  refine ⟨Complex.reCLM.compLp (hm.toLp _),?_⟩
  filter_upwards [Complex.reCLM.coeFn_compLp (hm.toLp _),hm.coeFn_toLp] with x hx he
  rw [hx,he]; rfl

namespace Rectangle
open Affine
variable {μ : Measure (Point d)} {a b : ENNReal} (R : Box d)

def jacobian := R.jacobian (Box.unit d)

theorem jacobian_top : jacobian R ≠ ⊤ := ENNReal.ofReal_ne_top

theorem jacobian_pos : 0 < jacobian R := by
  have hn : LinearMap.det (R.linear (Box.unit d)).toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
  exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hn))

theorem mass : (volume.restrict R.region).map (R.change (Box.unit d)) =
    jacobian R • uniformCube d := by
  have h := ((R.transport (Box.unit d)).restrict_preimage
    (Box.unit d).opened.measurableSet).map_eq
  rw [R.preimage,Measure.restrict_smul,(Box.unit d).same_law] at h
  exact h

def design (ha : a ≠ ⊤) (h : μ ≤ a • volume.restrict R.region) :
    Pull μ (uniformCube d) where
  map := R.change (Box.unit d)
  measurable := (R.change (Box.unit d)).measurable
  factor := a * jacobian R
  finite := ENNReal.mul_ne_top ha (jacobian_top _)
  dominated := by
    have ht := Measure.map_mono h (R.change (Box.unit d)).measurable
    rwa [Measure.map_smul,mass,← mul_smul] at ht

theorem lower (h : volume.restrict R.region ≤ b • μ) :
    uniformCube d ≤ ((jacobian R)⁻¹ * b) • μ.map (R.change (Box.unit d)) := by
  have ht := Measure.map_mono h (R.change (Box.unit d)).measurable
  rw [Measure.map_smul,mass] at ht
  have hh : (jacobian R)⁻¹ • jacobian R • uniformCube d ≤
      (jacobian R)⁻¹ • b • μ.map (R.change (Box.unit d)) := by
    apply Measure.le_iff.mpr
    intro A hA
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (Measure.le_iff.mp ht A hA) _
  rwa [← mul_smul,← mul_smul,ENNReal.inv_mul_cancel (jacobian_pos R).ne'
    (jacobian_top R),one_smul] at hh

def dilation : Euclidean d ≃L[ℝ] Euclidean d :=
  ((coordinates d).trans ((Box.unit d).linear R).toContinuousLinearEquiv).trans
    (coordinates d).symm

def shift := (coordinates d).symm R.a

theorem dilation_symm (x y : Euclidean d) :
    inner ℝ (dilation R x) y = inner ℝ x (dilation R y) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply,Real.inner_apply]
  let b := (R.b i - R.a i) / ((Box.unit d).b i - (Box.unit d).a i)
  change b * x i * y i = x i * (b * y i)
  ring

theorem coordinate (x : Point d) :
    dilation R (reflect d x) - shift R = reflect d ((Box.unit d).change R x) := by
  change dilation R (-(coordinates d).symm x) - (coordinates d).symm R.a =
    -(coordinates d).symm ((Box.unit d).change R x)
  rw [map_neg]
  apply (coordinates d).injective
  rw [map_sub,map_neg,map_neg,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  change -((Box.unit d).linear R x) - R.a = -(R.a + (Box.unit d).linear R (x-0))
  rw [sub_zero]
  abel

end Rectangle
end AHT.Common.Approximation
