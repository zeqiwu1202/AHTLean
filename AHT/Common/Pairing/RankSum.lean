import AHT.Common.Pairing.Constant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Rank of the local projections

Compare the ranks on every subspace of columns simultaneously. Perturbing
one active block enlarges the image of its support and leaves all other
image dimensions at least as large for sufficiently small parameters.
-/

namespace AHT.Common.Pairing
noncomputable section

open Filter Topology Module

variable {E H : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- In adapted bases the rank-sized minor at zero is the identity.
Its determinant remains nonzero on a neighborhood of zero. -/
theorem rank_persists [FiniteDimensional ℝ H] (U : Submodule ℝ E) (N : E →ₗ[ℝ] H) (T : ℝ → E →ₗ[ℝ] H)
    (he : T 0 = N) (hc : ∀ x, Continuous (fun t => T t x)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), finrank ℝ (U.map N) ≤ finrank ℝ (U.map (T t)) := by
  let W := U.map N
  let b := finBasis ℝ W
  have hx (i : Fin (finrank ℝ W)) : ∃ x ∈ U, N x = (b i).val := (b i).property
  choose x hx hN using hx
  let F := b.equivFun.toLinearMap.comp W.subtype.leftInverse
  have hb (i : Fin (finrank ℝ W)) : F (N (x i)) = b.equivFun (b i) := by
    rw [hN]
    exact congrArg b.equivFun (LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr W.subtype_injective) (b i))
  let minor (t : ℝ) := Matrix.of fun i j => F (T t (x j)) i
  have hid : minor 0 = 1 := by
    ext i j
    rw [show minor 0 i j = F (T 0 (x j)) i from rfl,he,hb,b.equivFun_self,Matrix.one_apply]
    simp only [eq_comm]
  have hcont : Continuous minor := continuous_matrix fun i j =>
    (continuous_apply i).comp (F.continuous_of_finiteDimensional.comp (hc (x j)))
  have hn : (minor 0).det ≠ 0 := by simp [hid]
  filter_upwards [hcont.matrix_det.continuousAt.eventually_ne hn] with t ht
  let y : Fin (finrank ℝ W) → U.map (T t) := fun i => ⟨_,x i,hx i,rfl⟩
  have hy : LinearIndependent ℝ y := LinearIndependent.of_comp (F.comp (U.map (T t)).subtype)
    (Matrix.linearIndependent_cols_of_det_ne_zero ht)
  simpa only [Fintype.card_fin] using hy.fintype_card_le_finrank

omit [FiniteDimensional ℝ E] in
theorem rank_one_image (U : Submodule ℝ E) (N T : E →ₗ[ℝ] H)
    (f : E →ₗ[ℝ] ℝ) {u : E} {w : H} {t : ℝ} (hu : u ∈ U) (hz : N u = 0)
    (hf : f u ≠ 0) (ht : t ≠ 0) (h : ∀ x, T x = N x + t • (f x • w)) :
    U.map T = U.map N ⊔ ℝ ∙ w := by
  have hw : w ∈ U.map T := by
    rw [← (U.map T).smul_mem_iff hf,← (U.map T).smul_mem_iff ht]
    exact ⟨u,hu,by rw [h,hz,zero_add]⟩
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [h]
    exact Submodule.mem_sup.mpr ⟨_,⟨x,hx,rfl⟩,_,
      Submodule.mem_span_singleton.mpr ⟨t * f x,mul_smul _ _ _⟩,rfl⟩
  refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr hw)
  rintro _ ⟨x,hx,rfl⟩
  have hv := (U.map T).sub_mem (show T x ∈ U.map T from ⟨x,hx,rfl⟩)
    ((U.map T).smul_mem t ((U.map T).smul_mem (f x) hw))
  rwa [h,add_sub_cancel_right] at hv

variable {K X G : Type*} [Fintype K] [Fintype X] [AddCommGroup G] [Module ℝ G]
    (M : E →ₗ[ℝ] H) (A : K → G →ₗ[ℝ] H) (B : K → E →ₗ[ℝ] (X → ℝ))

omit [FiniteDimensional ℝ E] in
/-- Only the i-th matrix changes, by t times w (Bᵢu)ᵀ. -/
theorem rank_one_pencil (Z : K → (X → ℝ) →ₗ[ℝ] G) {u : E} {i : K} (hi : B i u ≠ 0) (w : G) :
    ∃ (f : E →ₗ[ℝ] ℝ) (Y : ℝ → K → (X → ℝ) →ₗ[ℝ] G),
      f u ≠ 0 ∧ ∀ t x, pencil M A B (Y t) x = pencil M A B Z x + t • (f x • A i w) := by
  classical
  let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨fun x => B i u ⬝ᵥ x,fun _ _ => dotProduct_add _ _ _⟩,fun c x => dotProduct_smul c _ x⟩
  refine ⟨φ.comp (B i),fun t j => Z j + if j = i then t • φ.smulRight w else 0,
    mt dotProduct_self_eq_zero.mp hi,fun t x => ?_⟩
  have hh (j : K) :
      A j ((Z j + if j = i then t • φ.smulRight w else 0) (B j x)) =
        A j (Z j (B j x)) + if j = i then t • (φ (B j x) • A j w) else 0 := by
    by_cases he : j = i <;> simp [he]
  simp only [pencil_apply,hh,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,LinearMap.comp_apply,add_assoc]

/-- A kernel vector gives a strict drop on its support. The constant
column keeps the image nonzero, so this support has dimension at least two. -/
theorem rank_sum_full_rank [Nonempty K] [FiniteDimensional ℝ H] {e : E} {n m : ℕ}
    (hme : M e ≠ 0) (hb : ∀ i, B i e = 0) (hm : 2*n ≤ m)
    (hf : ∀ I : Finset K, finrank ℝ (columns B I) * Fintype.card K ≤
      Fintype.card K + (n-1) * I.card)
    (hr : ∀ I : Finset K, m * I.card ≤ finrank ℝ (rows A I) * Fintype.card K) :
    ∃ Z, Function.Injective (pencil M A B Z) := by
  classical
  let score := fun Z => ∑ I : Finset K, finrank ℝ ((columns B I).map (pencil M A B Z))
  have hbd : BddAbove (Set.range score) := by
    refine ⟨∑ I : Finset K, finrank ℝ (columns B I),?_⟩
    rintro _ ⟨Z,rfl⟩
    exact Finset.sum_le_sum fun _ _ => Submodule.finrank_map_le _ _
  obtain ⟨Z,hZ⟩ := Nat.sSup_mem (Set.range_nonempty score) hbd
  refine ⟨Z,(injective_iff_map_eq_zero _).mpr fun u hz => ?_⟩
  by_contra hu
  let I := active B u
  let U := columns B I
  let N := pencil M A B Z
  have huU : u ∈ U := mem_columns.mpr fun _ hi => inactive B hi
  have heU : e ∈ U := mem_columns.mpr fun i _ => hb i
  have hdrop : finrank ℝ (U.map N) < finrank ℝ U := by
    have hk : 0 < finrank ℝ ↥(U ⊓ LinearMap.ker N) := by
      apply Nat.pos_of_ne_zero
      intro he
      have hmem : u ∈ U ⊓ LinearMap.ker N := ⟨huU,hz⟩
      exact hu (by rwa [Submodule.finrank_eq_zero.mp he,Submodule.mem_bot] at hmem)
    exact (Nat.lt_add_of_pos_right hk).trans_eq (dimension_step U N)
  have hpos : 0 < finrank ℝ (U.map N) := by
    apply Nat.pos_of_ne_zero
    intro he
    have hmem : M e ∈ U.map N := ⟨e,heU,by simp [N,pencil_apply,hb]⟩
    exact hme (by rwa [Submodule.finrank_eq_zero.mp he,Submodule.mem_bot] at hmem)
  have hrows : finrank ℝ U ≤ finrank ℝ (rows A I) := by
    have h₁ : 2 * Fintype.card K ≤ finrank ℝ U * Fintype.card K :=
      Nat.mul_le_mul_right _ (by omega)
    have h₂ := Nat.mul_le_mul_right I.card (show 2*(n-1) ≤ m by omega)
    rw [Nat.mul_assoc] at h₂
    have h₃ := hf I
    change finrank ℝ U * _ ≤ _ at h₃
    have h₄ := hr I
    exact Nat.le_of_mul_le_mul_right (by omega) (Fintype.card_pos (α := K))
  have hnew : ∃ i ∈ I, ∃ w, A i w ∉ U.map N := by
    by_contra! hall
    have hs : rows A I ≤ U.map N :=
      iSup_le fun i => iSup_le fun hi => by rintro _ ⟨w,rfl⟩; exact hall i hi w
    exact hdrop.not_ge (hrows.trans (Submodule.finrank_mono hs))
  obtain ⟨i,hi,w,hw⟩ := hnew
  obtain ⟨f,Y,hf',hY⟩ := rank_one_pencil M A B Z ((mem_active B).mp hi) w
  let T := fun t => pencil M A B (Y t)
  have he : T 0 = N := LinearMap.ext fun x => by simp [T,N,hY]
  have hc (x : E) : Continuous (fun t => T t x) := by simp only [T,hY]; fun_prop
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ J : Finset K,
      finrank ℝ ((columns B J).map N) ≤ finrank ℝ ((columns B J).map (T t)) :=
    eventually_all.mpr fun J => rank_persists _ _ _ he hc
  obtain ⟨t,ht,hp'⟩ := ((show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin).and
    (hp.filter_mono nhdsWithin_le_nhds)).exists
  have hgain : finrank ℝ (U.map N) < finrank ℝ (U.map (T t)) := by
    rw [rank_one_image U N (T t) f huU hz hf' ht (hY t)]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left
      (fun h => hw ((Submodule.span_singleton_le_iff_mem ..).mp (le_sup_right.trans h))))
  have hlt : score Z < score (Y t) := Finset.sum_lt_sum (fun J _ => hp' J)
    ⟨I,Finset.mem_univ _,hgain⟩
  exact hlt.not_ge ((le_csSup hbd (Set.mem_range_self (Y t))).trans_eq hZ.symm)

end
end AHT.Common.Pairing
