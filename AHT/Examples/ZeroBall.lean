import AHT.Examples.ShapeBall
import AHT.Examples.Tensor
import AHT.Examples.FlatGeometry

/-! The closed structural ball with zero baseline under any of the four
restrictions that contain the origin. -/

open MeasureTheory AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Domain
open Bump FourierSpace

variable {m n : ℕ} {X : Set (ProductPoint m n)} {D : StructuralDomain X}
    {p R : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*p}
    {P : (ProductPoint m n → ℝ) → Prop}

def separates (D : StructuralDomain X) (P : (ProductPoint m n → ℝ) → Prop) : Prop :=
  ∀ {B : ℝ} (K : Classes (Candidates (ProductPoint m n) B))
    (φ : Candidates (ProductPoint m n) B), φ.val = 0 → 0 < B →
    (∀ ψ ∈ K.restricted, P ψ.val) →
    ∃ (b : ℝ) (F : Baseline D.partialRectangle B (1/2)), F.h = φ ∧
      ContDiff ℝ ∞ F.v ∧ HasCompactSupport F.v ∧ tsupport F.v ⊆ D.G ∧
      LowerBound.Geometry F K b 1

def realizes (D : StructuralDomain X) (hp : ((m+n:ℕ):ℝ) < 2*p)
    (R : ℝ) (P : (ProductPoint m n → ℝ) → Prop) : Prop :=
  ∃ (H : Ball X (flatten m n) hp R) (b : ℝ)
    (Z : StructuralData D H.classes (observation X hp) b 1),
    (∀ ψ, ψ ∈ H.classes.restricted ↔ ψ ∈ H.classes.full ∧ P ψ.val) ∧
    Z.radius = R ∧ Z.base = 0 ∧ Nonempty (LocalNull Z p 0)

set_option maxHeartbeats 600000 in
theorem zero_ball (hX : MeasurableSet X) (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R)
    (hP : P 0) (hs : separates D P)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ D.U → ∃ e : Sobolev X hp, ‖e‖ ≤ C * fourierNorm p g ∧
      (∀ x ∈ D.U ×ˢ D.V, observation X hp e x = g x.1) ∧
      (∀ x ∈ D.G, observation X hp e x = 0) ∧ P (observation X hp e)) :
    realizes D hp R P := by
  obtain ⟨C,hC,hl'⟩ := hl
  have hi : ‖(0 : Sobolev X hp)‖ < R := by rwa [norm_zero]
  have hz : P (observation X hp 0) := by rwa [map_zero]
  let H := subclass hX hp P 0 hi.le hz
  let φ := H.candidate 0 hi.le
  have hm (ψ) : ψ ∈ H.classes.restricted ↔ ψ ∈ H.classes.full ∧ P ψ.val := mem
  obtain ⟨b,F,he,hd,hc,ht,hg⟩ :=
    hs H.classes φ (map_zero (observation X hp)) (bound_pos hp hR.le)
      (fun ψ hψ => ((hm ψ).mp hψ).2)
  have hφ : φ ∈ H.classes.restricted := ⟨0,⟨hi.le,hz⟩,rfl⟩
  obtain ⟨Z,hz',_,hr⟩ := data (D := D) (e := 0) (φ := φ) (restricts hp D.dimension)
    rfl hi hφ H.full he hd hc ht hg
  refine ⟨H,b,Z,hm,hr,hz',extension Z hC one_pos ?_⟩
  intro g hd hc ht _ _
  obtain ⟨e,he,hU,hG,hP'⟩ := hl' g hd hc ht
  refine ⟨e,he,hU,hG,?_⟩
  intro ψ hψ hy
  apply (hm ψ).mpr
  rw [hz',zero_add] at hy
  exact ⟨hψ,hy ▸ hP'⟩

theorem coordinate_ball (hX : MeasurableSet X) (hb : Bornology.IsBounded X)
    (hn : 0 < n) (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R)
    (hG : ∀ x ∈ D.G, x.1 ∉ D.U) (hs : separates D P)
    (hP : ∀ (φ : ProductPoint m n → ℝ) (f : Point m → ℝ),
      Set.EqOn φ (f ∘ Prod.fst) X → P φ) : realizes D hp R P := by
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) (m+n)]
  obtain ⟨C,hC,hl⟩ := coordinate_lift D.dimension hn hp' le_rfl hb (restricts hp D.dimension)
  apply zero_ball hX hp hR (hP 0 0 (fun _ _ => rfl)) hs
  refine ⟨C,hC,?_⟩
  intro g hd hc ht
  obtain ⟨e,he,hy⟩ := hl g hd hc
  have hh : Set.EqOn (observation X hp e) (g ∘ Prod.fst) X := by
    intro x hx
    rw [hy,Set.indicator_of_mem hx]
  exact ⟨e,he,fun _ hx => hh (D.sub hx),fun x hx => (hh (D.geo hx)).trans
    (image_eq_zero_of_notMem_tsupport (f := g) (mt (@ht x.1) (hG x hx))),hP _ _ hh⟩

end AHT.Examples.Domain
