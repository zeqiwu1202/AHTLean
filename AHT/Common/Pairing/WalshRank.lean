import AHT.Common.Pairing.LocalRank
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Dimension of supported subspaces of a finite Walsh system -/

namespace AHT.Common.Pairing
noncomputable section
open Module
open scoped RealInnerProductSpace

abbrev Vec (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- Rows give the values of p Walsh products on k equally sized cells.
The Gram relation is unnormalized, so the diagonal equals k. -/
structure Walsh (ι : Type*) [Fintype ι] (p : ℕ) where
  row : ι → Vec p
  sign : ∀ i j, (row i j)^2 = 1
  gram : ∀ a b, ∑ i, row i a * row i b = if a = b then (Fintype.card ι : ℝ) else 0

namespace Walsh

variable {ι : Type*} [Fintype ι] {p : ℕ} (W : Walsh ι p)

theorem row_norm (i : ι) : ‖W.row i‖^2 = (p : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs,sq_abs,W.sign]

theorem isometry (v : Vec p) :
    ∑ i, ⟪W.row i,v⟫^2 = Fintype.card ι * ‖v‖^2 := by
  have he (i : ι) : ⟪W.row i,v⟫^2 =
      ∑ a, ∑ b, v a * v b * (W.row i a * W.row i b) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
      star_trivial,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm]
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,W.gram,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Real.norm_eq_abs,sq_abs]
  ring

theorem support_bound (K : Submodule ℝ (Vec p)) (I : Finset ι)
    (h : ∀ v ∈ K, ∀ i ∉ I, ⟪W.row i,v⟫ = 0) :
    finrank ℝ K * Fintype.card ι ≤ p * I.card := by
  classical
  let e := stdOrthonormalBasis ℝ K
  have he (a : Fin (finrank ℝ K)) :
      ∑ i ∈ I, ⟪W.row i,(e a).val⟫^2 = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_subset (Finset.subset_univ I) (f := fun i => ⟪W.row i,(e a).val⟫^2)
      (by intro i _ hi; simp [h _ (e a).property i hi])]
    rw [W.isometry]
    change _ * ‖e a‖^2 = _
    rw [e.orthonormal.1,one_pow,mul_one]
  have hi (i : ι) : ∑ a, ⟪W.row i,(e a).val⟫^2 ≤ (p:ℝ) := by
    simp_rw [← Submodule.inner_orthogonalProjection_eq_of_mem_right,e.sum_sq_inner_left]
    exact (pow_le_pow_left₀ (norm_nonneg _) (K.norm_orthogonalProjection_apply_le _) 2).trans_eq
      (W.row_norm i)
  have ht := Finset.sum_le_sum (s := I) (fun i _ => hi i)
  rw [Finset.sum_comm] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [Nat.mul_comm p]
  exact_mod_cast ht

end Walsh

variable {ι E F : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]

structure Group (ι E : Type*) [Fintype ι] [AddCommGroup E] [Module ℝ E] where
  p : ℕ
  W : Walsh ι p
  D : E →ₗ[ℝ] Vec p

/-- Groups are processed from high to low order. After restricting to
the previous kernels, a constant polynomial has zero current derivative.
The terminal clause expresses that only constants remain and the input
has mean zero. -/
def Eliminates (B : ι → E →ₗ[ℝ] F) :
    List (Group ι E) → Submodule ℝ E → Prop
  | [], K => K = ⊥
  | g :: gs, K => (∀ x ∈ K, ∀ i, B i x = 0 → ⟪g.W.row i,g.D x⟫ = 0) ∧
    Eliminates B gs (K ⊓ LinearMap.ker g.D)

variable [FiniteDimensional ℝ E]

theorem dimension_step (K : Submodule ℝ E) (D : E →ₗ[ℝ] F) :
    finrank ℝ (K.map D) + finrank ℝ ↥(K ⊓ LinearMap.ker D) = finrank ℝ K := by
  have he := (D.domRestrict K).finrank_range_add_finrank_ker
  have hk := (Submodule.equivMapOfInjective K.subtype K.subtype_injective
    (LinearMap.ker (D.domRestrict K))).finrank_eq
  rw [LinearMap.range_domRestrict,hk,LinearMap.ker_domRestrict,Submodule.map_comap_eq,
    Submodule.range_subtype] at he
  exact he

theorem Eliminates.bound {B : ι → E →ₗ[ℝ] F} {gs : List (Group ι E)} {K : Submodule ℝ E}
    (h : Eliminates B gs K) (I : Finset ι) :
    finrank ℝ ↥(K ⊓ columns B I) * Fintype.card ι ≤ (gs.map Group.p).sum * I.card := by
  induction gs generalizing K with
  | nil =>
    change K = ⊥ at h
    simp [h]
  | cons g gs ih =>
    rw [Eliminates] at h
    have hh := ih h.2
    have hb := g.W.support_bound ((K ⊓ columns B I).map g.D) I (by
      rintro _ ⟨x,⟨hx,hc⟩,rfl⟩ i hi
      exact h.1 x hx i (mem_columns.mp hc i hi))
    rw [← dimension_step (K ⊓ columns B I) g.D,inf_right_comm,Nat.add_mul,
      List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add hb hh

end
end AHT.Common.Pairing
