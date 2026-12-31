import AHT.Power.MeasurableMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Feasible subspaces at arbitrary ranks

Extend the guided range up to dimension J. For the augmented space,
start with the retained subspace and fill it out inside the direct sum
of that space and the orthogonal guided directions. The dimension
inequality allows a choice even if the projection of the retained
subspace into the guided one has deficient rank.
-/

namespace AHT.Power.MatrixOps
noncomputable section
open Module Spectral
open scoped InnerProductSpace

variable {E F R : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]

theorem intermediate_dimension {L U : Submodule ℝ F} (h : L ≤ U)
    {d : ℕ} (hl : finrank ℝ L ≤ d) (hu : d ≤ finrank ℝ U) :
    ∃ W : Submodule ℝ F, L ≤ W ∧ W ≤ U ∧ finrank ℝ W = d := by
  induction d, hl using Nat.le_induction with
  | base => exact ⟨L,le_rfl,h,rfl⟩
  | succ m _ ih =>
    obtain ⟨W,hl,hw,hd⟩ := ih (Nat.le_of_succ_le hu)
    have hn : ¬ (U : Set F) ⊆ W := by
      intro hh
      have hh' := Submodule.finrank_mono (show U ≤ W from hh)
      omega
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
    exact ⟨W ⊔ Submodule.span ℝ {x},hl.trans le_sup_left,
      sup_le hw ((Submodule.span_singleton_le_iff_mem x U).mpr hx),
      (Submodule.finrank_sup_span_singleton hx').trans (congrArg (·+1) hd)⟩

theorem intermediate_frame {L U : Submodule ℝ F} (h : L ≤ U)
    (hl : finrank ℝ L ≤ finrank ℝ E) (hu : finrank ℝ E ≤ finrank ℝ U) :
    ∃ V : E →ₗᵢ[ℝ] F, (L : Set F) ⊆ Set.range V ∧ Set.range V ⊆ U := by
  obtain ⟨W,hl',hu',hd⟩ := intermediate_dimension h hl hu
  let e : E ≃ₗᵢ[ℝ] W :=
    (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ W) (finCongr hd.symm)
  refine ⟨W.subtypeₗᵢ.comp e.toLinearIsometry,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hl' hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  · rintro _ ⟨y,rfl⟩
    exact hu' (e y).property

theorem exists_completion (hEF : finrank ℝ E ≤ finrank ℝ F) (T : E →L[ℝ] F) :
    ∃ V : E →ₗᵢ[ℝ] F, Set.range T ⊆ Set.range V := by
  obtain ⟨V,h,_⟩ := intermediate_frame (L := LinearMap.range T.toLinearMap)
    (U := ⊤) le_top (LinearMap.finrank_range_le _) (by rw [finrank_top]; exact hEF)
  exact ⟨V,h⟩

theorem augmented_dimension (L U : Submodule ℝ F) :
    finrank ℝ U ≤ finrank ℝ ↥(L ⊔ (U ⊓ Lᗮ)) := by
  have he := L.finrank_sup_add_finrank_inf_eq (U ⊓ Lᗮ)
  have hd : Disjoint L (U ⊓ Lᗮ) := L.orthogonal_disjoint.mono_right inf_le_right
  rw [hd.eq_bot,finrank_bot] at he
  have hu := U.finrank_sup_add_finrank_inf_eq Lᗮ
  have hl := L.finrank_add_finrank_orthogonal
  have hh := (U ⊔ Lᗮ).finrank_le
  omega

theorem exists_augment (hRE : finrank ℝ R ≤ finrank ℝ E)
    (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) :
    ∃ A : E →ₗᵢ[ℝ] F, Selected V B A ∧ Set.range B ⊆ Set.range A := by
  let L := LinearMap.range B.toLinearMap
  let U := LinearMap.range V.toLinearMap
  have he : finrank ℝ U = finrank ℝ E :=
    LinearMap.finrank_range_of_inj (f := V.toLinearMap) V.injective
  have hl : finrank ℝ L ≤ finrank ℝ E := (LinearMap.finrank_range_le B.toLinearMap).trans hRE
  obtain ⟨A,ha,hb⟩ := intermediate_frame le_sup_left hl
    (he.symm.le.trans (augmented_dimension L U))
  refine ⟨A,?_,ha⟩
  intro x
  obtain ⟨_,⟨u,rfl⟩,_,⟨⟨v,rfl⟩,hv⟩,hx⟩ := Submodule.mem_sup.mp (hb (Set.mem_range_self x))
  exact ⟨u,v,(analysis_zero B _).mpr (fun y => (L.mem_orthogonal' _).mp hv _ ⟨y,rfl⟩),hx.symm⟩

end
end AHT.Power.MatrixOps
