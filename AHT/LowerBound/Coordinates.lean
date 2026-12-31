import AHT.LowerBound.Uniform

/-! The full-coordinate construction uses the very same structural
domain and uniform law as the first-block construction. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

abbrev ProductPoint (m n : ℕ) := Point m × Point n

variable {m n : ℕ} {U : Set (Point m)} {V : Set (Point n)}
    {X G : Set (ProductPoint m n)}

def flatten (m n : ℕ) : ProductPoint m n ≃ᵐ Point (m+n) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem flatten_volume (m n : ℕ) : MeasurePreserving (flatten m n) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ℝ))

theorem flatten_open (m n : ℕ) : IsOpenMap (flatten m n) :=
  ((Homeomorph.sumPiEquivProdPi (Fin m) (Fin n) (fun _ => ℝ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finSumFinEquiv)).isOpenMap

def rectangleImage (U : Set (Point m)) (V : Set (Point n)) :=
  flatten m n '' (U ×ˢ V)

theorem rectangleImage_open (hu : IsOpen U) (hv : IsOpen V) :
    IsOpen (rectangleImage U V) :=
  flatten_open m n _ (hu.prod hv)

theorem rectangleImage_interior (hu : IsOpen U) (hv : IsOpen V)
    (hU : U.Nonempty) (hV : V.Nonempty) : (interior (rectangleImage U V)).Nonempty := by
  rw [(rectangleImage_open hu hv).interior_eq]
  exact (hU.prod hV).image _

theorem flatten_mem {x : ProductPoint m n} :
    flatten m n x ∈ rectangleImage U V ↔ x ∈ U ×ˢ V :=
  (flatten m n).injective.mem_set_image

def Rectangle.flattened (hX : 0 < volume.real X) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hG : MeasurableSet G)
    (hu : U ×ˢ V ⊆ X) (hg : Disjoint (U ×ˢ V) G) :
    Rectangle (Uniform.law volume X) (rectangleImage U V) where
  π := flatten m n
  meas := (flatten m n).measurable
  region := U ×ˢ V
  geo := G
  region_meas := hU.prod hV
  geo_meas := hG
  apart := hg
  V := volume.real X
  R := 1
  vol := hX
  factor := one_pos
  integral S _ hs f := by
    have he : flatten m n ⁻¹' S ⊆ U ×ˢ V := fun _ hx => flatten_mem.mp (hs hx)
    rw [Set.inter_eq_self_of_subset_right he, Uniform.integral (he.trans hu),
      (flatten_volume m n).setIntegral_preimage_emb (flatten m n).measurableEmbedding,mul_one]

end AHT.LowerBound
