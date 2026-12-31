import AHT.Examples.Domain
import AHT.Examples.OtherGeometry

/-! Pull a smooth separating direction back to a pair of coordinate
blocks, preserving Lebesgue normalization and the separation constant. -/

open MeasureTheory AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Domain
open Bump

variable {m n : ℕ} {X : Set (ProductPoint m n)}
    {D : StructuralDomain X} {B τ c : ℝ}
    {K : Classes (Candidates (ProductPoint m n) B)}

theorem flat_positive (D : StructuralDomain X) (hX : MeasurableSet X) :
    0 < volume.real (flatten m n '' X) := by
  have h := (flatten_volume m n).measure_preimage
    (((flatten m n).measurableSet_image.mpr hX).nullMeasurableSet (μ := volume))
  rw [Set.preimage_image_eq _ (flatten m n).injective] at h
  rw [Measure.real_def,← h]
  exact D.positive

def flatQ (D : StructuralDomain X) (hX : MeasurableSet X) :
    Rectangle (Uniform.law volume (flatten m n '' X)) (rectangleImage D.U D.V) where
  π := id
  meas := measurable_id
  region := rectangleImage D.U D.V
  geo := flatten m n '' D.G
  region_meas := (rectangleImage_open D.openU D.openV).measurableSet
  geo_meas := (flatten m n).measurableSet_image.mpr D.openG.measurableSet
  apart := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp D.disjoint hx ((flatten m n).injective he ▸ hy)
  V := volume.real (flatten m n '' X)
  R := 1
  vol := flat_positive D hX
  factor := one_pos
  integral S _ hs f := by
    have h : S ⊆ flatten m n '' X := hs.trans (Set.image_mono D.sub)
    rw [Set.preimage_id,Set.inter_eq_right.mpr hs,Uniform.integral h,mul_one]
    rfl

theorem flat_uniform (D : StructuralDomain X) (hX : MeasurableSet X) :
    Geometry.UniformDomain (flatQ D hX) volume (flatten m n '' X) :=
  ⟨rfl,rfl,Set.image_mono D.geo⟩

def flatCandidate (φ : Candidates (ProductPoint m n) B) : Candidates (Point (m+n)) B :=
  ⟨φ.val ∘ (flatten m n).symm,φ.property.1.comp (flatten m n).symm.measurable,
    fun _ => φ.property.2 _⟩

def flatClasses (K : Classes (Candidates (ProductPoint m n) B)) :
    Classes (Candidates (Point (m+n)) B) where
  full := flatCandidate '' K.full
  restricted := flatCandidate '' K.restricted
  subset := Set.image_mono K.subset
  inhabited := K.inhabited.image _

theorem pullback (hX : MeasurableSet X) {φ : Candidates (ProductPoint m n) B}
    {H : Baseline (flatQ D hX) B τ}
    (hh : H.h = flatCandidate φ) (hd : ContDiff ℝ ∞ H.v) (hc : HasCompactSupport H.v)
    (hs : tsupport H.v ⊆ (flatQ D hX).geo) (hg : LowerBound.Geometry H (flatClasses K) c 1) :
    ∃ F : Baseline D.partialRectangle B τ, F.h = φ ∧ ContDiff ℝ ∞ F.v ∧
      HasCompactSupport F.v ∧ tsupport F.v ⊆ D.G ∧ LowerBound.Geometry F K c 1 := by
  have hsub := Set.image_mono (f := flatten m n) D.geo
  have hpos := flat_positive D hX
  let v := H.v ∘ linear m n
  have hts : tsupport v ⊆ D.G := fun x hx => (flatten m n).injective.mem_set_image.mp
    (hs (tsupport_comp_subset_preimage H.v (linear m n).continuous hx))
  have hmass : (∫ x in D.G, |v x|) = 1 := by
    have h : (∫ y in flatten m n '' D.G, |H.v y| ∂Uniform.law volume (flatten m n '' X)) =
      1 / volume.real (flatten m n '' X) := H.mass
    rw [Uniform.integral hsub,(flatten_volume m n).setIntegral_image_emb
      (flatten m n).measurableEmbedding] at h
    exact (div_left_inj' hpos.ne').mp h
  apply Geometry.smooth_direction (uniform D) H.level H.bound φ K
    (hd.comp (linear m n).contDiff) (hc.comp_homeomorph (linear m n).toHomeomorph)
    hts hmass hg.positive
  intro t ht ht' ψ hψ
  have h : c*t ≤ volume.real (flatten m n '' X) * ∫ y in flatten m n '' D.G,
    |(flatCandidate ψ).val y - H.h.val y - t * H.v y| ∂Uniform.law volume (flatten m n '' X) :=
    hg.lower t ht ht' _ ⟨ψ,hψ,rfl⟩
  rw [Uniform.integral hsub,mul_div_cancel₀ _ hpos.ne',
    (flatten_volume m n).setIntegral_image_emb (flatten m n).measurableEmbedding,hh] at h
  simp only [flatCandidate,Function.comp_apply,MeasurableEquiv.symm_apply_apply] at h
  exact h

end AHT.Examples.Domain
