import AHT.Common.Support.Family
import AHT.Common.Kernel.Diagonal

/-! Realize the operator mixture by a mixture of the actual cube couplings.
The finite-rank adjustment is the explicit bounded density in Step 3. -/
noncomputable section
open MeasureTheory AHT.LowerBound.Bump AHT.Common.BRS AHT.Common.Spline
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {A B : CubeL2 k →L[ℝ] CubeL2 d} {t : ℝ}

structure Realization (A : CubeL2 k →L[ℝ] CubeL2 d) where
  law : Measure (Point d × Point k)
  probability : IsProbabilityMeasure law
  w : law.map Prod.fst = uniformCube d
  x : law.map Prod.snd = uniformCube k
  inner : Represents law A

attribute [instance] Realization.probability

namespace Realization
variable (P : Realization A) (Q : Realization B) (ht : t ∈ Set.Ioo (0:ℝ) 1)

theorem integrable (f : CubeL2 k) (g : CubeL2 d) :
    Integrable (fun z => f z.2 * g z.1) P.law :=
  operator.integrable ⟨measurable_snd,P.x⟩ ⟨measurable_fst,P.w⟩ f g

def blend (ht : t ∈ Set.Ioo (0:ℝ) 1) (P : Realization A) (Q : Realization B) :
    Realization (Geometry.blend t A B) where
  law := ENNReal.ofReal (1-t) • P.law + ENNReal.ofReal t • Q.law
  probability := by
    constructor
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2.le) ht.1.le,sub_add_cancel,ENNReal.ofReal_one]
  w := by
    rw [Measure.map_add _ _ measurable_fst,Measure.map_smul,Measure.map_smul,P.w,Q.w,← add_smul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2.le) ht.1.le,sub_add_cancel,ENNReal.ofReal_one,
      one_smul]
  x := by
    rw [Measure.map_add _ _ measurable_snd,Measure.map_smul,Measure.map_smul,P.x,Q.x,← add_smul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2.le) ht.1.le,sub_add_cancel,ENNReal.ofReal_one,
      one_smul]
  inner f g := by
    rw [Geometry.blend,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      P.inner f g,Q.inner f g,integral_add_measure
        ((P.integrable f g).smul_measure ENNReal.ofReal_ne_top)
        ((Q.integrable f g).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal ht.1.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2.le),smul_eq_mul,smul_eq_mul]

def patch {X : Order κ k} {W : Order θ d} {n : ℕ} {δ : ℝ}
    (h : Kernel.Balanced (uniformCube d) (uniformCube k) (Kernel.density X W n δ)) :
    Realization (Kernel.patch h) where
  law := _
  probability := h.probability
  w := h.first
  x := h.second
  inner := operator.joint _ _

end Realization
end AHT.Common.Support
