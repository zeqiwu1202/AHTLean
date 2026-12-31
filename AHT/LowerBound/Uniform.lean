import AHT.LowerBound.Subcells

/-! Normalized volume on a structural domain, with or without an unused
block of coordinates. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

namespace Uniform
variable {X : Type*} [MeasurableSpace X] {ξ : Measure X} {D : Set X}

def law (ξ : Measure X) (D : Set X) := (ξ D)⁻¹ • ξ.restrict D

theorem ac : law ξ D ≪ ξ.restrict D :=
  Measure.AbsolutelyContinuous.rfl.smul_left _

theorem probability (h : 0 < ξ.real D) : IsProbabilityMeasure (law ξ D) := by
  have hs := ENNReal.toReal_pos_iff.mp h
  constructor
  rw [law,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel hs.1.ne' hs.2.ne]

theorem integral {S : Set X} (h : S ⊆ D) (f : X → ℝ) :
    ∫ x in S, f x ∂law ξ D = (∫ x in S, f x ∂ξ) / ξ.real D := by
  rw [law,Measure.restrict_smul,Measure.restrict_restrict_of_subset h,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,Measure.real_def,div_eq_inv_mul]

theorem displacement {S : Set X} (h : S ⊆ D) {v : X → ℝ}
    (hv : ∫ x in S, |v x| ∂ξ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ x in S, |δ * v x| ∂law ξ D = δ / ξ.real D := by
  simp only [abs_mul,abs_of_nonneg hδ,integral h,integral_const_mul,hv,mul_one]

end Uniform

namespace Rectangle
variable {d m : ℕ} {U : Set (Point d)}

def full {X G : Set (Point d)} (hX : 0 < volume.real X) (hU : MeasurableSet U)
    (hG : MeasurableSet G) (hu : U ⊆ X) (hg : Disjoint U G) :
    Rectangle (Uniform.law volume X) U where
  π := id
  meas := measurable_id
  region := U
  geo := G
  region_meas := hU
  geo_meas := hG
  apart := hg
  V := volume.real X
  R := 1
  vol := hX
  factor := one_pos
  integral S _ hs f := by
    rw [Set.preimage_id,Set.inter_eq_self_of_subset_right hs,mul_one]
    exact Uniform.integral (hs.trans hu) f

def product {X G : Set (Point d × Point m)} {V : Set (Point m)}
    (hX : 0 < volume.real X) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hG : MeasurableSet G) (hv : 0 < volume.real V)
    (hu : U ×ˢ V ⊆ X) (hg : Disjoint (U ×ˢ V) G) :
    Rectangle (Uniform.law volume X) U where
  π := Prod.fst
  meas := measurable_fst
  region := U ×ˢ V
  geo := G
  region_meas := hU.prod hV
  geo_meas := hG
  apart := hg
  V := volume.real X
  R := volume.real V
  vol := hX
  factor := hv
  integral S _ hs f := by
    have he : U ×ˢ V ∩ Prod.fst ⁻¹' S = S ×ˢ V :=
      Set.ext (fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩)
    rw [he,Uniform.integral ((Set.prod_mono hs (Set.Subset.refl V)).trans hu)]
    rw [integrate_first f S V]

end Rectangle
end AHT.LowerBound
