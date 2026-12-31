import Mathlib.Data.Real.StarOrdered
import AHT.Common.Pairing.Grafting
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-! # The degree and nonvanishing of the Gram determinant -/

namespace AHT.Common.Pairing
noncomputable section

open Matrix

variable {m n : ℕ}
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def gramDet (N : Mat m n) := (Nᵀ * N).det

theorem gramDet_ne_zero (N : Mat m n) :
    gramDet N ≠ 0 ↔ Function.Injective N.mulVec := by
  rw [gramDet,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro h x y he
    apply (Matrix.mulVec_injective_iff_isUnit.mpr h)
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]
  · intro h
    have he := Matrix.PosDef.one.conjTranspose_mul_mul_same h
    rw [Matrix.mul_one,Matrix.conjTranspose_eq_transpose_of_trivial] at he
    exact he.isUnit

theorem poly_gramDet {E : Type} [AddCommGroup E] [Module ℝ E]
    (N : E → Mat m n) (h : ∀ i j, Poly 1 (fun z => N z i j)) :
    Poly (2*n) (fun z => gramDet (N z)) := by
  have hh (i j : Fin n) : Poly 2 (fun z => ((N z)ᵀ * N z) i j) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact Poly.sum _ (fun k z => N z k i * N z k j) (fun k _ => (h k i).times (h k j))
  simp only [gramDet,Matrix.det_apply']
  refine Poly.sum _ (fun (σ : Equiv.Perm (Fin n)) z => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, ((N z)ᵀ * N z) (σ i) i) ?_
  intro σ _
  have hp := Poly.prod Finset.univ (fun i z => ((N z)ᵀ * N z) (σ i) i)
    (fun i _ => hh _ _)
  rw [Finset.card_univ,Fintype.card_fin] at hp
  exact hp.scale _

end
end AHT.Common.Pairing
