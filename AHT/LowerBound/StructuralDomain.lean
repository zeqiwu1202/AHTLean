import AHT.LowerBound.Coordinates
import AHT.LowerBound.SobolevMinimax

/-! A common structural support and one baseline for all three experiments.
The enlarged coordinate block for the dense experiment uses the same law. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AHT.LowerBound
open Bump

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B τ s u w cD δ₀ : ℝ} {K : Classes (Candidates (ProductPoint m n) B)}
    {Y : F →ₗ[ℝ] ProductPoint m n → ℝ} {A : E →ₗ[ℝ] Point d → ℝ}

structure StructuralDomain (X : Set (ProductPoint m n)) where
  dimension : 0 < m
  positive : 0 < volume.real X
  U : Set (Point m)
  V : Set (Point n)
  G : Set (ProductPoint m n)
  openU : IsOpen U
  openV : IsOpen V
  openG : IsOpen G
  nonemptyU : U.Nonempty
  nonemptyV : V.Nonempty
  volumeV : 0 < volume.real V
  sub : U ×ˢ V ⊆ X
  geo : G ⊆ X
  disjoint : Disjoint (U ×ˢ V) G

namespace StructuralDomain
variable (D : StructuralDomain X)

abbrev partialRectangle : Rectangle (Uniform.law volume X) D.U :=
  Rectangle.product D.positive D.openU.measurableSet D.openV.measurableSet
    D.openG.measurableSet D.volumeV D.sub D.disjoint

abbrev wholeRectangle : Rectangle (Uniform.law volume X) (rectangleImage D.U D.V) :=
  Rectangle.flattened D.positive D.openU.measurableSet D.openV.measurableSet
    D.openG.measurableSet D.sub D.disjoint

def restricts (X : Set (ProductPoint m n)) (Y : F →ₗ[ℝ] ProductPoint m n → ℝ) (p : ℝ) :=
  ∀ g : Point (m+n) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ f : F, ‖f‖ ≤ fourierNorm p g ∧ Y f = X.indicator (g ∘ flatten m n)

theorem direct (h : restricts X Y ((m+n:ℕ)*u)) :
    DirectLift D.wholeRectangle Y (localSize ((m+n:ℕ)*u) 0) where
  outside _ hx hn := Set.disjoint_left.mp D.disjoint (flatten_mem.mp hn) hx
  lift g hg hc hs := by
    obtain ⟨f,hf,he⟩ := h g hg hc
    refine ⟨f,hf.trans (le_add_of_nonneg_right (supNorm_nonneg hg hc 0)),?_⟩
    rw [he]
    funext x
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
      rfl
    rw [Set.indicator_of_notMem hx]
    symm
    by_contra hn
    exact hx (D.sub (flatten_mem.mp (hs (subset_tsupport _ hn))))

end StructuralDomain

variable {D : StructuralDomain X}

structure StructuralData (D : StructuralDomain X) (K : Classes (Candidates (ProductPoint m n) B))
    (Y : F →ₗ[ℝ] ProductPoint m n → ℝ) (cD δ₀ : ℝ) where
  radius : ℝ
  h : Candidates (ProductPoint m n) B
  base : F
  v : F
  base_eq : Y base = h.val
  interior : ‖base‖ < radius
  restricted : h ∈ K.restricted
  ball : ∀ f : F, ‖f‖ ≤ radius → ∃ φ ∈ K.full, Y f = φ.val
  measurable : Measurable (Y v)
  T : ℝ
  nonneg : 0 ≤ T
  bounded : ∀ x, |Y v x| ≤ T
  support : ∀ x, x ∉ D.G → Y v x = 0
  mass : ∫ x in D.G, |Y v x| = 1
  c_pos : 0 < cD
  δ_pos : 0 < δ₀
  lower : ∀ t, 0 < t → t ≤ δ₀ → ∀ φ ∈ K.restricted,
    cD*t ≤ ∫ x in D.G, |φ.val x - h.val x - t * Y v x|

namespace StructuralData
variable (Z : StructuralData D K Y cD δ₀) (hB : 0 < B) (ht : τ ∈ Set.Ioo (0:ℝ) 1)

def baseline {k : ℕ} {U : Set (Point k)}
    (Q : Rectangle (Uniform.law volume X) U) (hG : Q.geo = D.G)
    (hV : Q.V = volume.real X) : Baseline Q B τ where
  level := ht
  bound := hB
  h := Z.h
  v := Y Z.v
  measurable := Z.measurable
  T := Z.T
  nonneg := Z.nonneg
  bounded := Z.bounded
  support _ hx := Z.support _ (by rwa [← hG])
  mass := by rw [hG,hV,Uniform.integral D.geo,Z.mass]

def maintained {k : ℕ} {U : Set (Point k)}
    (Q : Rectangle (Uniform.law volume X) U) (hG : Q.geo = D.G)
    (hV : Q.V = volume.real X) : Interior (Z.baseline hB ht Q hG hV) K Y where
  radius := Z.radius
  h := Z.base
  v := Z.v
  h_eq := Z.base_eq
  v_eq := rfl
  interior := Z.interior
  restricted := Z.restricted
  ball := Z.ball

theorem geometry {k : ℕ} {U : Set (Point k)}
    (Q : Rectangle (Uniform.law volume X) U) (hG : Q.geo = D.G)
    (hV : Q.V = volume.real X) : Geometry (Z.baseline hB ht Q hG hV) K cD δ₀ := by
  apply Geometry.of_uniform Z.c_pos Z.δ_pos rfl hV (by rw [hG]; exact D.geo)
  intro t ht ht' φ hφ
  rw [hG]
  exact Z.lower _ ht ht' φ hφ

end StructuralData
end AHT.LowerBound
