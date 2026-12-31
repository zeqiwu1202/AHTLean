import AHT.LowerBound.CoordinateNorm

/-! Minimax lower bounds in the original coordinates.
Here u = pₓ/(m+n), w = p_w/d and s = p_R/m. Both structural
experiments use the same maintained and restricted classes on X. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B τ s u w cD δ₀ : ℝ} {K : Classes (Candidates (ProductPoint m n) B)}
    {Y : F →ₗ[ℝ] ProductPoint m n → ℝ} {A : E →ₗ[ℝ] Point d → ℝ}
    {D : StructuralDomain X} {W : Set (Point d)} {α f R : ℝ}

def canonicalProblem (K : Classes (Candidates (ProductPoint m n) B))
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (X : Set (ProductPoint m n))
    (W : Set (Point d)) (A : E →ₗ[ℝ] Point d → ℝ) (f R : ℝ) :=
  (design d (ProductPoint m n) B ht).problem K
    (regular K ht (volume.restrict X) (volume.restrict W) A f R)

variable (Z : StructuralData D K Y cD δ₀)
    (hB : 0 < B) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (W₀ : InstrumentDomain W A w)
    (hX : StructuralDomain.restricts X Y ((m+n:ℕ)*u))
    (hu : 0 ≤ u) (hw : 0 < w) (huw : u ≤ w)
    (hf : 0 < f) (hR : 0 < R) (hα : α < 1)
include Z hB W₀ hX hu hw huw hf hR hα

/-- The dense term also applies when the local smoothness is infinite. -/
theorem canonical_dense :
    (canonicalProblem K ht X W A f R).randomBound (denseRate w) α := by
  haveI := Uniform.probability D.positive
  have hk : 0 < m+n := Nat.add_pos_left D.dimension _
  exact sobolev_dense W₀ (Z.maintained hB ht D.wholeRectangle rfl rfl) (D.direct hX)
    (Z.geometry hB ht D.wholeRectangle rfl rfl) hk
    (rectangleImage_interior D.openU D.openV D.nonemptyU D.nonemptyV)
    hu hw huw Uniform.ac hf hR hα

omit hα in
/-- The finite smoothness case, with all three terms and a common choice
of density and moment bounds. -/
theorem canonical_finite (L : LocalNull Z (m*s) r)
    (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s)
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, Z.h.val x + ε ≤ B) :
    Individual (canonicalProblem K ht X W A f R) s w := by
  haveI := Uniform.probability D.positive
  have hk : 0 < m+n := Nat.add_pos_left D.dimension _
  exact sobolev_finite W₀ (L.extension hB ht)
    (Z.geometry hB ht D.partialRectangle rfl rfl)
    (Z.maintained hB ht D.wholeRectangle rfl rfl) (D.direct hX)
    (Z.geometry hB ht D.wholeRectangle rfl rfl) hb D.dimension
    (by rw [D.openU.interior_eq]; exact D.nonemptyU) hk
    (rectangleImage_interior D.openU D.openV D.nonemptyU D.nonemptyV)
    hs hr hu hw huw Uniform.ac hf hR

end AHT.LowerBound
