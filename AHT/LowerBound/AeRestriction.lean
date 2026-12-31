import AHT.LowerBound.Three
import Mathlib.MeasureTheory.Measure.Support

/-! Relation between the pointwise restriction norm and the almost-everywhere
restriction in the paper. A support of an absolutely continuous law has
no isolated exceptional pieces of zero volume. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {Ω : Set X}
    {μ ν : Measure X}

/-- Every fixed topological support admitting a density has the same
support as restricted volume. -/
theorem support_restrict [OpensMeasurableSpace X] (hν : ν ≪ μ.restrict Ω) (hs : ν.support = Ω) :
    (μ.restrict Ω).support = Ω := by
  have h : IsClosed Ω := hs ▸ Measure.isClosed_support
  exact Set.Subset.antisymm (Measure.support_subset_of_isClosed h
    (ae_restrict_mem h.measurableSet)) (hs ▸ hν.support_mono)

/-- Normalization of a positive finite restriction does not change support. -/
theorem Uniform.support (hΩ : 0 < μ.real Ω) :
    (law μ Ω).support = (μ.restrict Ω).support := by
  have h : μ.restrict Ω ≪ law μ Ω := by
    intro s hs
    rw [law,Measure.smul_apply,smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (ENNReal.inv_ne_zero.mpr
      (ENNReal.toReal_pos_iff.mp hΩ).2.ne)
  exact Set.Subset.antisymm ac.support_mono h.support_mono

theorem flatten_continuous (m n : ℕ) : Continuous (flatten m n) :=
  ((Homeomorph.sumPiEquivProdPi (Fin m) (Fin n) (fun _ => ℝ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finSumFinEquiv)).continuous

namespace FourierSpace
variable {d : ℕ} {p : ℝ} {π : X → Point d} {hp : (d:ℝ) < 2*p}

/-- The minimum is attained among extensions agreeing almost everywhere.
The subset hypothesis covers open rectangles as well as closed supports. -/
theorem minimum_ae (hΩ : MeasurableSet Ω) (hπ : Continuous π)
    (hs : Ω ⊆ (μ.restrict Ω).support) (f : Space Ω π hp) :
    IsLeast ((fun F : Coeff d => ‖F‖) '' {F |
      (value hp F ∘ π) =ᵐ[μ.restrict Ω] eval Ω π hp f}) ‖f‖ := by
  have he : (value hp f.val ∘ π) =ᵐ[μ.restrict Ω] eval Ω π hp f := by
    rw [eval_eq]
    exact (ae_restrict_mem hΩ).mono fun _ hx => (Set.indicator_of_mem hx _).symm
  refine ⟨⟨f.val,he,rfl⟩,?_⟩
  rintro _ ⟨F,hF,rfl⟩
  have h : (μ.restrict Ω).support ⊆ {x | (value hp F ∘ π) x = (value hp f.val ∘ π) x} :=
    Measure.support_subset_of_isClosed
      (isClosed_eq ((continuous_value hp F).comp hπ) ((continuous_value hp f.val).comp hπ))
      (Filter.EventuallyEq.trans hF he.symm)
  apply (minimum Ω π hp f).2
  refine ⟨F,?_,rfl⟩
  rw [eval_eq]
  exact Set.indicator_congr fun x hx => h (hs hx)

end FourierSpace
end AHT.LowerBound
