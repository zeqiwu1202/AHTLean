import AHT.Common.Support.Narrow
import AHT.Common.Support.Lower

/-! A common structural coordinate map and two windows in the same smaller
rectangle. The localized assumptions pass to this rectangle unchanged. -/
noncomputable section
open MeasureTheory Set AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support

variable {m n d r : ℕ} {X : Set (ProductPoint m n)}
    {p R cD δ₀ q : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*p}
    {D : StructuralDomain X} {H : Ball X (flatten m n) hp R}

structure Coordinates (D : StructuralDomain X) where
  source : Box (m+n)
  contained : source.region ⊆ rectangleImage D.U D.V
  target : Box (m+n)
  chart : Chart X (flatten m n) source target
  away : Icc target.a target.b ⊆ (Box.unit (m+n)).region
  P : Window (narrow source D contained).U
  P' : Window (rectangleImage (narrow source D contained).U (narrow source D contained).V)

namespace Coordinates

theorem exists_coordinates (D : StructuralDomain X) : Nonempty (Coordinates D) := by
  obtain ⟨A,ha,ht⟩ := select_smaller D
  have hsub : flatten m n ⁻¹' A.region ⊆ X := fun _ hx => D.sub (flatten_mem.mp (ha hx))
  obtain ⟨S,hi,⟨T⟩⟩ := structural D A hsub ht
  let D' := narrow A D ha
  obtain ⟨P⟩ := window_exists D.dimension (U := D'.U)
    (by rw [D'.openU.interior_eq]; exact D'.nonemptyU)
  obtain ⟨P'⟩ := window_exists (Nat.add_pos_left D.dimension n)
    (rectangleImage_interior D'.openU D'.openV D'.nonemptyU D'.nonemptyV)
  exact ⟨A,ha,S,T,hi,P,P'⟩

variable (J : Coordinates D) (Z : Primitives D H cD δ₀)

abbrev region : StructuralDomain X := narrow J.source D J.contained

def baseline : Primitives J.region H cD δ₀ :=
  ⟨Z.h,Z.interior,Z.null,Z.v,Z.smooth,Z.compact,Z.support,Z.mass,Z.c_pos,Z.δ_pos,Z.lower⟩

def extend (L : Local Z q r) : Local (J.baseline Z) q r where
  ε := L.ε
  C := L.C
  small := L.small
  pos := L.pos
  extend g hg hc hs hn hu := by
    obtain ⟨φ,hφ,hb,he,hd⟩ := L.extend g hg hc
      (hs.trans (smaller_first J.source D J.contained)) hn hu
    exact ⟨φ,hφ,hb,fun x hx => he x (smaller J.source D J.contained hx),hd⟩

theorem in_patch : J.region.U ×ˢ J.region.V ⊆ flatten m n ⁻¹' J.source.region :=
  (blocks J.source).symm.subset

theorem image (x : ProductPoint m n) (hx : x ∈ J.region.U ×ˢ J.region.V) :
    J.chart.toFun x ∈ J.target.region := by
  rw [J.chart.forward_on (J.in_patch hx)]
  exact J.source.maps J.target (J.in_patch hx)

theorem separation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ J.region.U ×ˢ J.region.V, ε ≤ ‖J.chart.toFun x‖ := by
  let i : Fin (m+n) := ⟨0,Nat.add_pos_left D.dimension n⟩
  have ha : J.target.a ∈ Icc J.target.a J.target.b := ⟨le_rfl,fun j => (J.target.lt j).le⟩
  refine ⟨J.target.a i,(J.away ha i trivial).1,?_⟩
  intro x hx
  refine ((J.image x hx i trivial).1.le.trans (le_abs_self _)).trans ?_
  exact norm_le_pi_norm (J.chart.toFun x) i

end Coordinates
end AHT.Common.Support
