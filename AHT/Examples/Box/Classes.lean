import AHT.Examples.Box.Entropy

/-! Endpoints for the three restrictions on a general rectangle. -/
open MeasureTheory AHT.LowerBound AHT.Power
noncomputable section
namespace AHT.Examples.Box
open Bump FourierSpace Spectrum Domain
variable {m n k : ℕ} {X : Set (ProductPoint m n)} {p R q : ℝ}
  {hp : ((m+n:ℕ):ℝ) < 2*p} {H : Ball X (flatten m n) hp R} {B : Sides (m+n)}

def closedProduct (X : Set (ProductPoint m n)) :=
  ∃ a b : Point (m+n), (∀ i, a i < b i) ∧
    ∀ x, x ∈ X ↔ ∀ i, flatten m n x i ∈ Set.Icc (a i) (b i)

theorem sides (h : closedProduct X) : ∃ B, Rectangle X B := by
  obtain ⟨a,b,h,hX⟩ := h
  let D : Sides (m+n) :=
    ⟨fun i => (a i + b i)/2,fun i => (b i - a i)/2,fun i => by linarith [h i]⟩
  refine ⟨D,fun x => (hX x).trans (forall_congr' fun i => ?_)⟩
  rw [toCube,abs_div,abs_of_pos (D.pos i),div_le_iff₀ (D.pos i),abs_le,Set.mem_Icc]
  simp only [D]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem additive (hNP : NicklPoetscher) (hX : closedProduct X) (hR : 0 ≤ R)
    (hk : 0 < k) {I : Type*} [Fintype I] {s : I → Finset (Fin (m+n))}
    (hs : ∀ i, (s i).card ≤ k)
    (hH : ∀ φ ∈ H.classes.restricted, Domain.additive X s φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (k / p) := by
  obtain ⟨_,h⟩ := sides hX
  exact additive_upper hNP h hR hk hs hH

theorem partial_linear (hNP : NicklPoetscher) (hX : closedProduct X) (hR : 0 ≤ R)
    (hm : 0 < m) (hH : ∀ φ ∈ H.classes.restricted, partialLinear X φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (m / p) := by
  obtain ⟨_,h⟩ := sides hX
  exact partial_upper hNP h hR hm hH

theorem single_index (hNP : NicklPoetscher) (hX : closedProduct X) (hR : 0 ≤ R)
    (hd : 0 < m+n) (hH : ∀ φ ∈ H.classes.restricted, singleIndex X φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (1 / p) := by
  obtain ⟨_,h⟩ := sides hX
  exact single_upper hNP h hR hd hH

end AHT.Examples.Box
