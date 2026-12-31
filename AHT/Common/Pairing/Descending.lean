import AHT.Common.Pairing.Diagonal

/-! # Derivative orders are selected in decreasing total degree -/

namespace AHT.Common.Pairing.LeadingTable
noncomputable section

open Matrix
open scoped RealInnerProductSpace

variable {K E : Type} [Fintype K] [Zero E] {n : ℕ}
    {B : K → Matrix {a : E // a ≠ 0} (Fin n) ℝ} (T : LeadingTable B)

variable (D : T.Differential) [Nonempty K]

include D in
theorem descend (b : Fin n) (hb : T.ord b = 0)
    (C : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hc : C (Pi.single b 1) = 1) (S : Finset (Fin n)) (U : Submodule ℝ (Fin n → ℝ))
    (hn : ∀ j ∈ S, T.ord j ≠ 0)
    (hC : U ≤ LinearMap.ker C)
    (hU : ∀ x ∈ U, ∀ j ∉ S, j ≠ b → x j = 0) :
    ∃ gs : List (Group K (Fin n → ℝ)), (gs.map Group.p).sum = S.card ∧
      Eliminates (fun i => (B i).toLin') gs U := by
  classical
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨k,hk,hm⟩ := S.exists_max_image (T.degree ∘ T.ord) h
      let A := S.filter fun j => T.ord j = T.ord k
      have hs : A ⊆ S := Finset.filter_subset _ _
      have ha : A.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
      have hh : ∀ j ∈ A, T.ord j = T.ord k := fun _ hj => (Finset.mem_filter.mp hj).2
      let g := T.batch A hh
      have hl (x : Fin n → ℝ) (hx : x ∈ U) (j : Fin n) (hj : j ∉ A) :
          x j = 0 ∨ T.ord j ≠ T.ord k ∧ T.degree (T.ord j) ≤ T.degree (T.ord k) := by
        by_cases hmem : j ∈ S
        · exact .inr ⟨fun he => hj (Finset.mem_filter.mpr ⟨hmem,he⟩),hm j hmem⟩
        by_cases he : j = b
        · rw [he,hb,T.zero]
          exact .inr ⟨(hn k hk).symm,Nat.zero_le _⟩
        exact .inl (hU x hx j hmem he)
      let V₀ := U ⊓ LinearMap.ker g.D
      have eq : {x | x ∈ U ∧ ∀ i, D.value i ⟨T.ord k,hn k hk⟩ x = 0} = (V₀ : Set _) := by
        ext x
        exact and_congr_right fun hx => T.derivative_kernel A hh D (hn k hk) x (hl x hx)
      let V := V₀.copy _ eq
      have hv : ∀ x ∈ V, ∀ j ∉ S \ A, j ≠ b → x j = 0 := by
        intro x hx j hj hbj
        by_cases hj' : j ∈ S
        · have hkern := T.derivative_kernel A hh D (hn k hk) x (hl x hx.1)
          exact take_zero A (hkern.mp hx.2) j
            (by_contra fun h => hj (Finset.mem_sdiff.mpr ⟨hj',h⟩))
        exact hU _ hx.1 _ hj' hbj
      obtain ⟨gs,hg,hel⟩ := ih (S \ A) (Finset.sdiff_ssubset hs ha) V
        (fun j hj => hn j (Finset.mem_sdiff.mp hj).1) (fun _ hx => hC hx.1) hv
      refine ⟨g::gs,?_,?_⟩
      · rw [List.map_cons,List.sum_cons,hg,add_comm]
        exact Finset.card_sdiff_add_card_eq_card hs
      rw [Eliminates]
      rw [show V = V₀ from Submodule.copy_eq _ _ _] at hel
      exact ⟨fun x hx i hi => T.recover A hh D (hn k hk) i x (hl x hx) hi,hel⟩
    · refine ⟨[],by simp [Finset.not_nonempty_iff_eq_empty.mp h],?_⟩
      change U = ⊥
      refine eq_bot_iff.mpr fun x hx => ?_
      have he : x = x b • Pi.single b (1:ℝ) := by
        funext j
        by_cases hj : j = b
        · simp [hj]
        simp [hj,hU x hx j (fun hj => h ⟨j,hj⟩) hj]
      have hz : C x = 0 := hC hx
      rw [he,map_smul,hc,smul_eq_mul,mul_one] at hz
      rw [Submodule.mem_bot,he,hz,zero_smul]

include D in
theorem free (j : Fin n) (hc : ∀ k, T.ord k = 0 ↔ k = j)
    (C : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hC : C (Pi.single j 1) = 1) :
    FreeCoefficients B (Pi.single j 1) := by
  obtain ⟨gs,hg,hel⟩ := T.descend D j ((hc j).mpr rfl) C hC (Finset.univ.erase j) (LinearMap.ker C)
    (fun k hk h => (Finset.mem_erase.mp hk).1 ((hc k).mp h)) le_rfl
    (fun _ _ k hk hne => (hk (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ k⟩)).elim)
  refine ⟨fun i => ?_,C,gs,hC,?_,hel⟩
  · rw [Matrix.mulVec_single_one]
    ext a
    change B i a j = 0
    exact T.lower i j a (by rw [(hc j).mpr rfl]; exact Ne.symm a.property)
      (by rw [(hc j).mpr rfl,T.zero]; exact Nat.zero_le _)
  · rw [hg,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]

omit [Nonempty K] in
include D in
theorem test {a : E} (ha : a ≠ 0) (h : ∀ j, T.ord j = a) : TestCoefficients B := by
  have hh : ∀ j ∈ Finset.univ, T.ord j = a := fun j _ => h j
  refine ⟨T.batch Finset.univ hh,?_,?_,fun x i hx =>
    T.recover _ hh D ha i x (fun j hj => (hj (Finset.mem_univ j)).elim) hx⟩
  · exact (Finset.card_univ.trans (Fintype.card_fin n)).symm
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact funext fun j => take_zero Finset.univ hx j (Finset.mem_univ _)

end
end AHT.Common.Pairing.LeadingTable
