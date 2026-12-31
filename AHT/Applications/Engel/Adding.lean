import AHT.Applications.Engel.Afriat

/-! Completeness of the seven-contrast parameterization. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel
open Matrix

structure Contrasts where
  H : Fin 8 → Fin 7 → ℝ
  zero : ∀ k, ∑ g, H g k = 0
  gram : ∀ j k, ∑ g, H g j * H g k = if j = k then 1 else 0

namespace Contrasts
variable (C : Contrasts)
abbrev Col := Option (Fin 7)

def encode : Matrix Col (Fin 8) ℝ := Matrix.of fun j g =>
  match j with
  | none => 1/8
  | some k => C.H g k

def decode : Matrix (Fin 8) Col ℝ := Matrix.of fun g j =>
  match j with
  | none => 1
  | some k => C.H g k

theorem invert : C.decode * C.encode = 1 := by
  apply (Matrix.mul_eq_one_comm_of_card_eq Col (Fin 8) ℝ (by simp [Col])).mp
  ext j k
  cases j <;> cases k <;> simp [encode,decode,Matrix.mul_apply,Matrix.one_apply,
    ← Finset.mul_sum,C.zero,C.gram]

def shares (α : Fin 7 → ℝ) (g : Fin 8) := 1/8 + ∑ k, C.H g k * α k

def shift (α : Fin 7 → ℝ) (g : Fin 8) := ∑ k, C.H g k * α k

theorem centered (α : Fin 7 → ℝ) : ∑ g, C.shift α g = 0 := by
  unfold shift
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,C.zero]

theorem adding_up (α : Fin 7 → ℝ) : ∑ g, C.shares α g = 1 := by
  change ∑ g, ((1:ℝ)/8 + C.shift α g) = 1
  rw [Finset.sum_add_distrib,centered]
  norm_num

theorem full (y : Fin 8 → ℝ) (hy : ∑ g, y g = 1) :
    C.shares (fun k => ∑ g, C.H g k * y g) = y := by
  have h : C.decode.mulVec (C.encode.mulVec y) = y := by
    rw [mulVec_mulVec,invert,one_mulVec]
  refine Eq.trans ?_ h
  ext g
  simp [shares,decode,encode,mulVec,dotProduct,Fintype.sum_option,← Finset.mul_sum,hy]

theorem full_sieve {I : Type} (L : Submodule ℝ (I → ℝ)) (y : Fin 8 → I → ℝ)
    (hm : ∀ g, y g ∈ L) (hy : ∀ i, ∑ g, y g i = 1) :
    ∃ a : Fin 7 → I → ℝ, (∀ k, a k ∈ L) ∧
      ∀ i, C.shares (fun k => a k i) = fun g => y g i := by
  refine ⟨fun k => ∑ g, (C.H g k) • y g,fun k => ?_,fun i => ?_⟩
  · exact L.sum_mem fun g _ => L.smul_mem _ (hm g)
  · simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using C.full (fun g => y g i) (hy i)

theorem shape_adding_up (α β : Fin 7 → ℝ) :
    ∑ g, (C.shares α g + C.shift β g) = 1 := by
  rw [Finset.sum_add_distrib,adding_up,centered,add_zero]

end Contrasts
end AHT.Applications.Engel
