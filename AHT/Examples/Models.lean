import AHT.Examples.Regions
import AHT.Examples.SingleUpper

/-! The two structural primitives on every measurable bounded support
with nonempty interior, for the shape and coordinate-lift restrictions. -/

open MeasureTheory Metric AHT.LowerBound
noncomputable section
namespace AHT.Examples.Domain
open Bump Box Shape Additive FourierSpace

variable {m n : ℕ} {X : Set (ProductPoint m n)} {p R : ℝ}

def Model (X : Set (ProductPoint m n)) (hp : ((m+n:ℕ):ℝ) < 2*p) (R : ℝ)
    (P : (ProductPoint m n → ℝ) → Prop) (r : ℕ) : Prop :=
  ∃ (D : StructuralDomain X) (H : FourierSpace.Ball X (flatten m n) hp R) (b : ℝ)
    (Z : StructuralData D H.classes (observation X hp) b 1),
    (∀ ψ, ψ ∈ H.classes.restricted ↔ ψ ∈ H.classes.full ∧ P ψ.val) ∧
    Z.radius = R ∧ Nonempty (LocalNull Z p r)

theorem from_zero {hp : ((m+n:ℕ):ℝ) < 2*p} {D : StructuralDomain X}
    {P : (ProductPoint m n → ℝ) → Prop} (h : realizes D hp R P) : Model X hp R P 0 := by
  obtain ⟨H,b,Z,hm,hr,_,hl⟩ := h
  exact ⟨D,H,b,Z,hm,hr,hl⟩

theorem shape_model {X : Set (ProductPoint m 0)}
    (hm : 0 < m) (hX : MeasurableSet X) (hi : (interior X).Nonempty)
    (hb : Bornology.IsBounded X) (hp : ((m+0:ℕ):ℝ) < 2*p) (hR : 0 < R)
    {k : Rule m} (hk : admissible k) :
    Model X hp R (fun φ => restriction X φ k) (order k) := by
  obtain ⟨D,c,z,r,hc,hU,hG,_,hr,he⟩ := choose hm hi hb
  have hn : D.G.Nonempty := by rw [he]; exact nonempty_ball.mpr hr
  exact ⟨D,Shape.fourier_ball hX hb.isCompact_closure hp hR hk hc hU hn hG⟩

theorem interval_pos (x : ℝ) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball x r) :=
  positive isBounded_ball (by rw [isOpen_ball.interior_eq]; exact nonempty_ball.mpr hr)

theorem additive_model (hm : 0 < m) (hn : 0 < n) (hX : MeasurableSet X)
    (hi : (interior X).Nonempty) (hb : Bornology.IsBounded X)
    (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R)
    {I : Type*} [Fintype I] {s : I → Finset (Fin (m+n))}
    (hs : ∀ i, s i ≠ Finset.univ) (ht : ∃ i, s i = firstBlock m n) :
    Model X hp R (additive X s) 0 := by
  obtain ⟨D,_,z,r,_,_,_,hG,hr,he⟩ := choose hm hi hb
  have hJ := (congrArg (fun S => flatten m n '' S) he).trans (flat_ball z hr)
  exact from_zero (additive_ball hX hb hn hp hR hG hJ (fun _ => isOpen_ball)
    (fun _ => nonempty_ball.mpr hr) (fun _ => interval_pos _ hr) hs ht)

theorem partial_model (hm : 0 < m) (hn : 0 < n) (hX : MeasurableSet X)
    (hi : (interior X).Nonempty) (hb : Bornology.IsBounded X)
    (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R) : Model X hp R (partialLinear X) 0 := by
  obtain ⟨D,_,z,r,_,_,_,hG,hr,he⟩ := choose hm hi hb
  have hJ := (congrArg (fun S => flatten m n '' S) he).trans (flat_ball z hr)
  exact from_zero (partial_ball hX hb hn hp hR hG hJ (fun _ => isOpen_ball)
    (fun _ => nonempty_ball.mpr hr) (fun _ => interval_pos _ hr))

theorem single_model {X : Set (ProductPoint 1 n)}
    (hn : 0 < n) (hX : MeasurableSet X) (hi : (interior X).Nonempty)
    (hb : Bornology.IsBounded X) (hp : ((1+n:ℕ):ℝ) < 2*p) (hR : 0 < R) :
    Model X hp R (singleIndex X) 0 := by
  obtain ⟨D,_,z,r,_,_,_,hG,hr,he⟩ := choose one_pos hi hb
  exact from_zero (single_ball hX hb hn hp hR hG (show 0 < r/4 by positivity)
    (z := z) (by rw [he,show 4*(r/4) = r by ring]))

end AHT.Examples.Domain
