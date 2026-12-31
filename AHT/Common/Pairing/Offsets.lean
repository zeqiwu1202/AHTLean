import AHT.Common.Pairing.Span

/-! # Root permutation offsets span the moment matrix space -/

namespace AHT.Common.Pairing
noncomputable section

open Matrix

variable {ι U V : Type} [DecidableEq ι]

theorem perm_pair {i i' j j' : ι} (hi : i ≠ i') (hj : j ≠ j') :
    ∃ σ : Equiv.Perm ι, σ i = j ∧ σ i' = j' := by
  let τ := Equiv.swap i j
  have ht : τ i = j := Equiv.swap_apply_left _ _
  have h : j ≠ τ i' := ht ▸ τ.injective.ne hi
  exact ⟨Equiv.swap (τ i') j' * τ,by rw [Equiv.Perm.mul_apply,ht,
    Equiv.swap_apply_of_ne_of_ne h hj],by rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]⟩

variable [Fintype ι] (X : ι → V → ℝ) (Y : ι → U → ℝ)

def offset (σ : Equiv.Perm ι) : Matrix U V ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (Y (σ i)) (X i)

theorem offset_sum [Nonempty ι] (hx : ∑ i, X i = 0) : ∑ σ, offset X Y σ = 0 := by
  ext a b
  let k := Classical.choice ‹Nonempty ι›
  have h (i : ι) : ∑ σ : Equiv.Perm ι, Y (σ i) a = ∑ σ : Equiv.Perm ι, Y (σ k) a := by
    exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i k)) _ _
      (fun σ => by simp [Equiv.Perm.mul_apply])
  have he := congrFun hx b
  simp only [Finset.sum_apply,Pi.zero_apply] at he
  simp only [offset,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,Matrix.zero_apply,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,h,← Finset.mul_sum,he,mul_zero]

theorem offset_swap (σ : Equiv.Perm ι) {i j : ι} (hij : i ≠ j) :
    offset X Y σ - offset X Y (σ * Equiv.swap i j) =
      (Fintype.card ι : ℝ)⁻¹ • vecMulVec (Y (σ i) - Y (σ j)) (X i - X j) := by
  rw [offset,offset,← smul_sub,← Finset.sum_sub_distrib]
  apply congrArg ((Fintype.card ι : ℝ)⁻¹ • ·)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)]
  have hz : ∑ k ∈ (Finset.univ.erase i).erase j, (vecMulVec (Y (σ k)) (X k) -
      vecMulVec (Y ((σ * Equiv.swap i j) k)) (X k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hj,hk⟩ := Finset.mem_erase.mp hk
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk).1 hj,sub_self]
  rw [hz,add_zero]
  ext a b
  simp [Equiv.Perm.mul_apply,vecMulVec_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem vecMulVec_mem (S : Submodule ℝ (Matrix U V ℝ))
    (h : ∀ i j u v, vecMulVec (Y i - Y j) (X u - X v) ∈ S)
    (a : U → ℝ) (ha : a ∈ spanDiff Y) (b : V → ℝ) (hb : b ∈ spanDiff X) :
    vecMulVec a b ∈ S := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hy
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨u,v⟩,rfl⟩ := hx
      exact h i j u v
    | zero =>
      convert S.zero_mem using 1
      ext; simp [vecMulVec_apply]
    | add x y _ _ ih ig =>
      convert S.add_mem ih ig using 1
      exact vecMulVec_add _ _ _
    | smul c x _ ih =>
      convert S.smul_mem c ih using 1
      exact vecMulVec_smul _ _ _
  | zero => simp
  | add x y _ _ ih ig =>
    convert S.add_mem ih ig using 1
    exact add_vecMulVec _ _ _
  | smul c x _ ih =>
    convert S.smul_mem c ih using 1
    exact smul_vecMulVec _ _ _

theorem offset_span [Fintype U] [Fintype V] [Nonempty ι]
    (hx : spanDiff X = ⊤) (hy : spanDiff Y = ⊤) :
    spanDiff (offset X Y) = ⊤ := by
  classical
  let S := spanDiff (offset X Y)
  have h (i j u v : ι) : vecMulVec (Y i - Y j) (X u - X v) ∈ S := by
    by_cases hij : i = j
    · simp [hij]
    by_cases huv : u = v
    · rw [huv,sub_self]
      convert S.zero_mem using 1
      ext; simp [vecMulVec_apply]
    obtain ⟨σ,hi,hj⟩ := perm_pair huv hij
    have he := sub_mem_spanDiff (offset X Y) σ (σ * Equiv.swap u v)
    rw [offset_swap X Y σ huv,hi,hj] at he
    have hp : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simpa only [smul_inv_smul₀ hp] using S.smul_mem (Fintype.card ι : ℝ) he
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine S.sum_mem fun a _ => S.sum_mem fun b _ => ?_
  have he : Matrix.single a b (M a b) =
      vecMulVec (Pi.single a (M a b)) (Pi.single b (1:ℝ)) := by
    ext i j
    rw [Matrix.single_apply,vecMulVec_apply,Pi.single_apply,Pi.single_apply]
    by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi,hj,eq_comm]
  rw [he]
  exact vecMulVec_mem X Y S h _ (by rw [hy]; trivial) _ (by rw [hx]; trivial)

end
end AHT.Common.Pairing
