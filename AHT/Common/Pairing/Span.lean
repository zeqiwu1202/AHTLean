import AHT.Common.Pairing.Moments

/-! # Spanning by tree moment differences

Consider the finite-dimensional span of the moment differences.
The spanning argument uses the fact that this space is
invariant under each child map, hence under the sum of the residual
operators at the root. When that sum is injective its inverse preserves
the subspace as well. Centered root offsets then belong to this subspace.
-/

namespace AHT.Common.Pairing
noncomputable section

variable {ι A E : Type} [AddCommGroup E] [Module ℝ E]

theorem sub_mem_spanDiff (Z : ι → E) (t u : ι) : Z t - Z u ∈ spanDiff Z :=
  Submodule.subset_span ⟨(t,u),rfl⟩

theorem spanDiff_top_of_sum_zero [Fintype ι] [Nonempty ι] (Z : ι → E)
    (hz : ∑ i, Z i = 0) (hs : Submodule.span ℝ (Set.range Z) = ⊤) :
    spanDiff Z = ⊤ := by
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h := (spanDiff Z).sum_mem (t := Finset.univ) (fun j _ => sub_mem_spanDiff Z i j)
  rw [Finset.sum_sub_distrib,hz,sub_zero,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ] at h
  have hp : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simpa only [inv_smul_smul₀ hp] using (spanDiff Z).smul_mem (Fintype.card ι : ℝ)⁻¹ h

namespace Tree.Recurrence
variable [Fintype ι] [DecidableEq ι] {Z : Tree ι A → E} (R : Recurrence Z)

theorem part_mem (a : A) (i : ι) (v : E) (hv : v ∈ spanDiff Z) :
    R.part a i v ∈ spanDiff Z := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨t,u⟩,rfl⟩ := hv
    have ht := sub_mem_spanDiff Z (node a (Function.update (fun _ => u) i t))
      (node a (fun _ => u))
    rw [R.update,add_sub_cancel_left] at ht
    exact ht
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ig => rw [map_add]; exact Submodule.add_mem _ ih ig
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

variable [Fintype A]

def residual : E →ₗ[ℝ] E := ∑ a, (LinearMap.id - ∑ i, R.part a i)

omit [DecidableEq ι] in
theorem residual_apply (v : E) :
    R.residual v = ∑ a, (v - ∑ i, R.part a i v) := by
  simp only [residual,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.id_apply]

theorem residual_mem (v : E) (hv : v ∈ spanDiff Z) : R.residual v ∈ spanDiff Z := by
  rw [residual_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sub_mem _ hv
    (Submodule.sum_mem _ fun i _ => R.part_mem a i v hv)

theorem moment_mem [FiniteDimensional ℝ E] (hi : Function.Injective R.residual)
    (ho : ∑ a, R.offset a = 0) (t : Tree ι A) : Z t ∈ spanDiff Z := by
  have hm : (spanDiff Z).map R.residual = spanDiff Z :=
    Submodule.eq_of_le_of_finrank_le (by
      rintro _ ⟨v,hv,rfl⟩
      exact R.residual_mem v hv)
      (Submodule.equivMapOfInjective R.residual hi _).finrank_eq.le
  have hv : R.residual (Z t) ∈ spanDiff Z := by
    have hh := (spanDiff Z).sum_mem (t := Finset.univ)
      (fun a _ => sub_mem_spanDiff Z t (node a (fun _ => t)))
    simp only [R.eqn,sub_add_eq_sub_sub,Finset.sum_sub_distrib,ho,sub_zero] at hh
    rw [residual_apply,Finset.sum_sub_distrib]
    exact hh
  rw [← hm] at hv
  obtain ⟨v,hv,he⟩ := hv
  rwa [← hi he]

theorem span_top [FiniteDimensional ℝ E] [Nonempty A] (hi : Function.Injective R.residual)
    (ho : ∑ a, R.offset a = 0) (hs : spanDiff R.offset = ⊤) : spanDiff Z = ⊤ := by
  let t := Classical.choice (inferInstance : Nonempty (Tree ι A))
  have ht := R.moment_mem hi ho t
  have he (a : A) : R.offset a ∈ spanDiff Z := by
    have hh := R.moment_mem hi ho (node a (fun _ => t))
    rw [R.eqn] at hh
    simpa only [add_sub_cancel_right] using (spanDiff Z).sub_mem hh
      ((spanDiff Z).sum_mem (t := Finset.univ) (fun i _ => R.part_mem a i _ ht))
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact (spanDiff Z).sub_mem (he a) (he b)

end Tree.Recurrence
end
end AHT.Common.Pairing
