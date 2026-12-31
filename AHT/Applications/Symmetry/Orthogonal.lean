import AHT.Applications.Symmetry.Sieve

/-! The normalizing constants produce orthonormal columns under the
reference cube law. The dimension count therefore also holds for the
pointwise functions in the sieve. -/
open Real AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C]

abbrev dimension (p v : ℕ) (C : Type) [Fintype C] := Fintype.card (Coord p v C)

theorem dimension_eq (p v : ℕ) (C : Type) [Fintype C] :
    dimension p v C = p + v * Fintype.card C := by
  simp [dimension,Coord,mul_comm]

def flat (k : Multi p v C) : BRS.Index (dimension p v C) :=
  k ∘ (Fintype.equivFin _).symm

theorem flat_inj : Function.Injective (flat (p := p) (v := v) (C := C)) :=
  fun _ _ h => (Fintype.equivFin (Coord p v C)).symm.surjective.injective_comp_right h

def columnC (k : Multi p v C) : C(Point (dimension p v C),ℝ) :=
  Spline.product fun i => factor (flat k i)

theorem column_eval (k : Multi p v C) (x : Point (dimension p v C)) :
    columnC k x = term k (x ∘ Fintype.equivFin _) := by
  apply Fintype.prod_equiv (Fintype.equivFin (Coord p v C)).symm
  intro i
  simp [flat]

def column (k : Multi p v C) := cubeRep _ (columnC k)

theorem orth_columns : Orthonormal ℝ (column (p := p) (v := v) (C := C)) := by
  have h : Orthonormal ℝ (fun i => rep (factor i)) := by
    simp only [factor_rep]
    exact ψ_orth _
  exact (tensor_orth factor h).comp flat flat_inj

def avgC (S : Finset (Multi p v C)) :=
  (√(#S:ℝ))⁻¹ • ∑ k ∈ S, columnC k

theorem avg_eval (S : Finset (Multi p v C)) (x : Point (dimension p v C)) :
    avgC S x = averaged S (x ∘ Fintype.equivFin _) := by
  rw [averaged_apply,avgC,ContinuousMap.smul_apply,ContinuousMap.sum_apply]
  simp_rw [column_eval]
  rfl

def avgVec (S : Finset (Multi p v C)) := cubeRep _ (avgC S)

theorem pairwise_zero {S T : Finset (Multi p v C)} (h : Disjoint S T) :
    ⟪avgVec S,avgVec T⟫ = 0 := by
  unfold avgVec avgC
  simp only [map_smul,map_sum,real_inner_smul_left,real_inner_smul_right]
  have he : ⟪∑ k ∈ S, column k,∑ l ∈ T, column l⟫ = 0 := by
    rw [sum_inner]
    apply sum_eq_zero
    intro k hk
    rw [_root_.inner_sum]
    exact sum_eq_zero fun l hl => orth_columns.inner_eq_zero (show k ≠ l from
      fun hkl => disjoint_left.mp h hk (hkl.symm ▸ hl))
  exact (show (√(#T:ℝ))⁻¹ * ((√(#S:ℝ))⁻¹ *
    ⟪∑ k ∈ S, column k,∑ l ∈ T, column l⟫) = 0 by rw [he,mul_zero,mul_zero])

theorem avg_unit {S : Finset (Multi p v C)} (h : S.Nonempty) :
    ⟪avgVec S,avgVec S⟫ = 1 := by
  have hc : (0:ℝ) < #S := Nat.cast_pos.mpr (card_pos.mpr h)
  have he : ⟪∑ k ∈ S, column k,∑ k ∈ S, column k⟫ = (#S:ℝ) := by
    simpa using orth_columns.inner_sum (fun _ => 1) (fun _ => 1) S
  unfold avgVec avgC
  simp only [map_smul,map_sum,real_inner_smul_left,real_inner_smul_right]
  change (√(#S:ℝ))⁻¹ * ((√(#S:ℝ))⁻¹ * ⟪∑ k ∈ S, column k,∑ k ∈ S, column k⟫) = _
  rw [he,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hc.le,inv_mul_cancel₀ hc.ne']

variable [DecidableEq C] [Fintype G] [DecidableEq G] (p v : ℕ) (g : C → G) (L : ℕ)

theorem orthonormal : Orthonormal ℝ (fun i : level p v g L => avgVec i.val) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  split
  · subst j
    exact avg_unit (nonempty_level i.property)
  · rename_i h
    exact pairwise_zero (level_disjoint i.property j.property (mt Subtype.ext h))

theorem independent : LinearIndependent ℝ (fun i : level p v g L => averaged i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have he : (∑ i : level p v g L, c i • avgC i.val) = 0 := by
    ext x
    have hx := congrFun hc (x ∘ Fintype.equivFin (Coord p v C))
    simpa only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,avg_eval,
      ContinuousMap.zero_apply,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hx
  have hv : (∑ i : level p v g L, c i • avgVec i.val) = 0 := by
    simpa only [avgVec,map_sum,map_smul,map_zero] using congrArg (cubeRep _) he
  exact Fintype.linearIndependent_iff.mp (orthonormal p v g L).linearIndependent c hv

def size := #(level p v g L)

theorem size_eq : Module.finrank ℝ (sieve p v g L) = size p v g L := by
  have he : Set.range (fun i : level p v g L => averaged i.val) =
      averaged '' (level p v g L : Set (Finset (Multi p v C))) := by
    ext y
    exact ⟨fun ⟨i,hi⟩ => ⟨_,i.property,hi⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
  rw [sieve,← he,finrank_span_eq_card (independent p v g L),Fintype.card_coe]
  rfl

end AHT.Applications.Symmetry
