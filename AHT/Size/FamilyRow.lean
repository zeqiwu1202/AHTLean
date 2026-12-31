import AHT.Size.Retained
import AHT.RES.MatrixEvent

/-! # A row built directly from the population and sample matrix families -/

open MeasureTheory Real Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]

/-- The data needed in addition to the matrix family. The arbitrary null
element and its deterministic comparator are used only in the analysis. -/
structure NullData (D : Design H X W Z) (G : RES.Family S μ) where
  z : ∀ n, ι → ∀ i, W → Coords (S.k n i)
  meas : ∀ n p i, Measurable (z n p i)
  basis : ∀ n p i, (G.dict n p i).Y = z n p i ∘ D.w
  bound : ∀ n p i w, ‖z n p i w‖ ^ 2 ≤ G.D * S.J n i
  h : ι → H
  null : ∀ p, D.moment (μ p) (h p) = 0
  comparator : ℕ → ι → H
  fit : ∀ n, ι → ℕ → (Fin n → Z) → H
  badFit : ∀ n, ι → Set (Fin n → Z) := fun _ _ => ∅

namespace NullData

variable {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

def Q (G : RES.Family S μ) (n : ℕ) (p : ι) (i : ℕ) (x : Fin n → Z) :
    Coords (S.J n i) ≃ₗᵢ[ℝ] Coords (S.J n i) := by
  classical
  exact if h : (G.sample n p i x).Aligned (G.alignmentConstant * S.amplified n i)
    then Classical.choose h else LinearIsometryEquiv.refl ℝ _

def Λ (G : RES.Family S μ) (n : ℕ) (p : ι) (i : ℕ) (x : Fin n → Z) :=
  adjoint (G.sample n p i x).Λ

def rotated (G : RES.Family S μ) (n : ℕ) (p : ι) (i : ℕ) (x : Fin n → Z) :=
  adjoint ((G.sample n p i x).Λ.comp (rot (Q G n p i x)))

omit [∀ p, IsProbabilityMeasure (μ p)] in
theorem rotated_apply (G : RES.Family S μ) (n : ℕ) (p : ι) (i : ℕ) (x : Fin n → Z)
    (v : Coords (S.k n i)) :
    rotated G n p i x v = (Q G n p i x).symm (Λ G n p i x v) := by
  rw [rotated, adjoint_comp, adjoint_rot]
  rfl

omit [∀ p, IsProbabilityMeasure (μ p)] in
theorem rotation_error (G : RES.Family S μ) {n : ℕ} {p : ι} {i : ℕ} {x : Fin n → Z}
    (h : (G.sample n p i x).Aligned (G.alignmentConstant * S.amplified n i)) :
    ‖rotated G n p i x - analysisMap (G.pop n p i).A‖ ≤ G.alignmentConstant * S.amplified n i := by
  classical
  rw [rotated, analysisMap, ← map_sub, adjoint.norm_map, Q, dif_pos h]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (Classical.choose_spec h)

def slot (n : ℕ) (p : ι) (i : ℕ) : Slot H W Z n where
  K := S.k n i
  J := S.J n i
  z := U.z n p i
  meas := U.meas n p i
  A := analysisMap (G.pop n p i).A
  B := fun ω => rotated G n p i (original ω)
  fit := fun ω => U.fit n p i (original ω)
  d := 3 * (G.alignmentConstant * S.amplified n i)
  G := √(G.D * S.J n i)

def row (m n : ℕ) (p : ι) : Row H X W Z n where
  D := D
  P := μ p
  h := U.h p
  hₙ := U.comparator n p
  null := U.null p
  jhat ω := S.cutoff n (G.observed n p (original ω))
  selected ω i := i ∈ S.slots n (G.observed n p (original ω))
  below _ _ hi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  slot := U.slot n p
  exceptional := original ⁻¹' ({x | G.MatrixEvent m n p x}ᶜ ∪ U.badFit n p)

def objective (n : ℕ) (p : ι) (i : ℕ) (x : Fin n → Z) (h : H) :=
  ‖Λ G n p i x (Transfer.avg (fun k => obs D (U.z n p i) h (x k)))‖ ^ 2

theorem objective_eq (m n : ℕ) (p : ι) (i : ℕ) (ω : Space Z n) (h : H) :
    (U.row m n p).objective i h ω = U.objective n p i (original ω) h := by
  rw [Row.objective_eq]
  change ‖rotated G n p i (original ω) _‖ ^ 2 = _
  rw [rotated_apply, LinearIsometryEquiv.norm_map]
  rfl

theorem white (n : ℕ) (p : ι) (i : ℕ) (u v : Coords (S.k n i)) :
    (∫ x, ⟪u, U.z n p i (D.w x)⟫ * ⟪v, U.z n p i (D.w x)⟫ ∂μ p) = ⟪u,v⟫ := by
  have hw := (G.dict n p i).wy
  have he := hw.bilinear hw u v
  rw [hw.gram, one_apply, U.basis, real_inner_comm] at he
  simp only [Function.comp_apply] at he
  simpa only [real_inner_comm u (U.z _ _ _ _), real_inner_comm v (U.z _ _ _ _)] using he.symm

end NullData
end AHT.Size
