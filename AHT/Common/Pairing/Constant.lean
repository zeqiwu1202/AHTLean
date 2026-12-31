import AHT.Common.Pairing.Leading

/-! # Walsh rank bounds for the full local matrix

Separate the scalar coordinate for the constant on the column side.
Retain every test derivative on the row side. -/

namespace AHT.Common.Pairing
noncomputable section
open Module Matrix
open scoped RealInnerProductSpace

variable {K X Y : Type} [Fintype K] [Fintype Y] [DecidableEq Y] {m n : ℕ}

theorem all_test_rank (A : K → Matrix (Fin m) Y ℝ) (a : Group K (Fin m → ℝ))
    (hd : m = a.p) (hi : Function.Injective a.D)
    (ha : ∀ x i, (A i)ᵀ *ᵥ x = 0 → ⟪a.W.row i,a.D x⟫ = 0)
    (I : Finset K) :
    m * I.card ≤ finrank ℝ (rows (fun i => (A i).toLin') I) * Fintype.card K := by
  classical
  let P := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let L := rows (fun i => (A i).toLin') I
  let R : Submodule ℝ (Vec m) := L.map P.toLinearMap
  let D := a.D.comp P.symm.toLinearMap
  have hinj : Function.Injective D := hi.comp P.symm.injective
  have hb := a.W.support_bound (Rᗮ.map D) Iᶜ (by
    rintro _ ⟨x,hx,rfl⟩ i hi
    apply ha (P.symm x)
    ext j
    have hr : LinearMap.range (A i).toLin' ≤ L :=
      le_iSup_of_le i (le_iSup_of_le (by simpa using hi : i ∈ I) le_rfl)
    have hc : (A i).col j ∈ L := hr ⟨Pi.single j 1,Matrix.mulVec_single_one _ _⟩
    have h := (R.mem_orthogonal x).mp hx (P ((A i).col j)) ⟨_,hc,rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm] at h
    exact h)
  rw [← (Submodule.equivMapOfInjective D hinj Rᗮ).finrank_eq,← hd] at hb
  have hr : finrank ℝ L = finrank ℝ R :=
    (Submodule.equivMapOfInjective P.toLinearMap P.injective L).finrank_eq
  have hh := R.finrank_add_finrank_orthogonal
  simp only [Vec,finrank_euclideanSpace_fin] at hh
  have hx := congrArg (fun n => n * Fintype.card K) hh
  have hy := congrArg (fun n => m * n) I.card_add_card_compl
  change _ ≤ finrank ℝ L * _
  rw [hr]
  simp only [Nat.add_mul,Nat.mul_add] at hx hy
  apply Nat.le_of_add_le_add_right (b := finrank ℝ Rᗮ * Fintype.card K)
  exact (Nat.add_le_add_left hb _).trans_eq (hy.trans hx.symm)

variable {B : K → (Fin n → ℝ) →ₗ[ℝ] (X → ℝ)}
    {gs : List (Group K (Fin n → ℝ))}
    {C : (Fin n → ℝ) →ₗ[ℝ] ℝ}

theorem free_with_constant (h : Eliminates B gs (LinearMap.ker C)) (I : Finset K) :
    finrank ℝ (columns B I) * Fintype.card K ≤
      Fintype.card K + (gs.map Group.p).sum * I.card := by
  have hh := h.bound I
  rw [inf_comm] at hh
  rw [← dimension_step (columns B I) C,Nat.add_mul]
  refine Nat.add_le_add ?_ hh
  have hl := Nat.mul_le_mul_right (Fintype.card K) ((columns B I).map C).finrank_le
  rwa [finrank_self,one_mul] at hl

end
end AHT.Common.Pairing
