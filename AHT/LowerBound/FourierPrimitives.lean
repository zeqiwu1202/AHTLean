import AHT.LowerBound.FourierBall
import AHT.LowerBound.Canonical

/-! Primitive structural assumptions for the actual Fourier restriction ball.
The displacement is a smooth function in ordinary full coordinates. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AHT.LowerBound.FourierSpace
open Bump

variable {m n r : ℕ} {X : Set (ProductPoint m n)}
    {p R cD δ₀ q : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*p}
    {D : StructuralDomain X} {H : Ball X (flatten m n) hp R}

structure Primitives (D : StructuralDomain X) (H : Ball X (flatten m n) hp R)
    (cD δ₀ : ℝ) where
  h : Space X (flatten m n) hp
  interior : ‖h‖ < R
  null : h ∈ H.null
  v : Point (m+n) → ℝ
  smooth : ContDiff ℝ ∞ v
  compact : HasCompactSupport v
  support : tsupport v ⊆ flatten m n '' D.G
  mass : ∫ x in D.G, |v (flatten m n x)| = 1
  c_pos : 0 < cD
  δ_pos : 0 < δ₀
  lower : ∀ t, 0 < t → t ≤ δ₀ → ∀ φ ∈ H.null,
    cD*t ≤ ∫ x in D.G, |eval X (flatten m n) hp φ x - eval X (flatten m n) hp h x -
      t * v (flatten m n x)|

structure Local (Z : Primitives D H cD δ₀) (q : ℝ) (r : ℕ) where
  ε : ℝ
  C : ℝ
  small : 0 < ε
  pos : 0 < C
  extend : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ D.U → (∀ x, 0 ≤ g x) → fourierNorm q g + coordinateNorm r g ≤ ε →
    ∃ φ ∈ H.null, ‖φ - Z.h‖ ≤ C * fourierNorm q g ∧
      (∀ x ∈ D.U ×ˢ D.V, eval X (flatten m n) hp φ x = eval X (flatten m n) hp Z.h x + g x.1) ∧
      (∀ x ∈ D.G, eval X (flatten m n) hp φ x = eval X (flatten m n) hp Z.h x)

namespace Primitives
variable (Z : Primitives D H cD δ₀)

theorem support_geo (x : ProductPoint m n) (hx : x ∉ D.G) :
    Z.v (flatten m n x) = 0 := by
  by_contra hn
  exact hx ((flatten m n).injective.mem_set_image.mp
    (Z.support (subset_tsupport _ hn)))

theorem lift :
    ∃ f : Space X (flatten m n) hp, eval X (flatten m n) hp f = Z.v ∘ flatten m n := by
  obtain ⟨f,_,he⟩ := FourierSpace.smooth X (flatten m n) hp
    (Nat.add_pos_left D.dimension n) Z.v Z.smooth Z.compact
  refine ⟨f,he.trans ?_⟩
  funext x
  by_cases hx : x ∈ X
  · exact Set.indicator_of_mem hx _
  rw [Set.indicator_of_notMem hx]
  exact (Z.support_geo x (fun hg => hx (D.geo hg))).symm

def data : StructuralData D H.classes (eval X (flatten m n) hp) cD δ₀ where
  radius := R
  h := H.candidate Z.h Z.interior.le
  base := Z.h
  v := Z.lift.choose
  base_eq := rfl
  interior := Z.interior
  restricted := ⟨Z.h,Z.null,rfl⟩
  ball := H.full
  measurable := eval_measurable _ _ _ H.domain H.coordinates _
  T := constant hp * ‖Z.lift.choose‖
  nonneg := mul_nonneg (constant_nonneg hp) (norm_nonneg _)
  bounded := eval_bound _ _ _ _
  support x hx := by rw [Z.lift.choose_spec]; exact Z.support_geo x hx
  mass := by rw [Z.lift.choose_spec]; exact Z.mass
  c_pos := Z.c_pos
  δ_pos := Z.δ_pos
  lower t ht ht' φ hφ := by
    obtain ⟨f,hf,he⟩ := hφ
    rw [← he,Z.lift.choose_spec]
    exact Z.lower t ht ht' f hf

def localNull (L : Local Z q r) : LocalNull Z.data q r where
  ε := L.ε
  C := L.C
  small := L.small
  pos := L.pos
  extend g hg hc hs hn hu := by
    obtain ⟨f,hf,hb,he,hd⟩ := L.extend g hg hc hs hn hu
    exact ⟨H.candidate f (H.subset f hf),⟨f,hf,rfl⟩,f,rfl,hb,he,hd⟩

theorem margin : ∃ ε : ℝ, 0 < ε ∧ ∀ x, Z.data.h.val x + ε ≤ bound hp R :=
  ⟨1,one_pos,H.margin _ (H.classes.subset Z.data.restricted)⟩

end Primitives
end AHT.LowerBound.FourierSpace
