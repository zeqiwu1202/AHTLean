import AHT.Common.Pairing.CellMeans

/-! # Full span of centered monomial averages in arbitrary dimension -/

namespace AHT.Common.Pairing.Grid
noncomputable section

variable {δ M I : Type} [Fintype δ]

def tensor (v : δ → M → ℝ) (a : δ → M) := ∏ d, v d (a d)

variable [DecidableEq δ]

theorem tensor_update (d : δ) (u : δ → M → ℝ) (v : M → ℝ) (a : δ → M) :
    tensor (Function.update u d v) a = v (a d) * ∏ j ∈ Finset.univ.erase d, u j (a j) := by
  rw [tensor,← Finset.mul_prod_erase _ _ (Finset.mem_univ d),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

def tensorAt (d : δ) (u : δ → M → ℝ) : (M → ℝ) →ₗ[ℝ] ((δ → M) → ℝ) where
  toFun v := tensor (Function.update u d v)
  map_add' := by intros; funext a; simp only [tensor_update,Pi.add_apply,add_mul]
  map_smul' := by intros; funext a; simp only [tensor_update,Pi.smul_apply,smul_eq_mul,
    RingHom.id_apply,mul_assoc]

theorem tensor_span [Fintype M] [Nonempty I] (w : I → M → ℝ)
    (hw : Submodule.span ℝ (Set.range w) = ⊤) :
    Submodule.span ℝ (Set.range (fun x : δ → I => tensor (fun d => w (x d)))) = ⊤ := by
  classical
  let S := Submodule.span ℝ (Set.range (fun x : δ → I => tensor (fun d => w (x d))))
  have h (s : Finset δ) (v : δ → M → ℝ)
      (hv : ∀ d ∉ s, v d ∈ Set.range w) : tensor v ∈ S := by
    induction s using Finset.induction_on generalizing v with
    | empty =>
      choose x hx using fun d => hv d (Finset.notMem_empty d)
      exact Submodule.subset_span ⟨x,congrArg tensor (funext hx)⟩
    | @insert d s _ ih =>
      have hle : Submodule.span ℝ (Set.range w) ≤ S.comap (tensorAt d v) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        apply ih
        intro j hj
        by_cases he : j = d
        · subst j; rw [Function.update_self]; exact Set.mem_range_self _
        · rw [Function.update_of_ne he]; exact hv j (by simp [he,hj])
      rw [hw] at hle
      have he : tensor (Function.update v d (v d)) ∈ S :=
        hle (Submodule.mem_top (x := v d))
      rwa [Function.update_eq_self] at he
  apply top_unique
  intro v _
  rw [← decompose v]
  refine S.sum_mem fun a _ => S.smul_mem _ ?_
  have he : tensor (fun d => Pi.single (a d) (1:ℝ)) = Pi.single a (1:ℝ) := by
    funext b
    by_cases hb : b = a
    · subst b; simp [tensor]
    · obtain ⟨d,hd⟩ := Function.ne_iff.mp hb
      rw [Pi.single_eq_of_ne hb]
      exact Finset.prod_eq_zero (Finset.mem_univ d) (Pi.single_eq_of_ne hd _)
  rw [← he]
  exact h Finset.univ _ (by simp)

variable {κ q : ℕ}

/-- Nonconstant coordinatewise monomials of degrees at most κ. -/
abbrev Index (δ : Type) (κ : ℕ) := {a : δ → Fin (κ+1) // a ≠ 0}

def center : ((δ → Fin (κ+1)) → ℝ) →ₗ[ℝ] (Index δ κ → ℝ) where
  toFun w a := w a - w 0 * ∏ d, ((a.val d).val + 1 : ℝ)⁻¹
  map_add' := by intros; funext; simp only [Pi.add_apply]; ring
  map_smul' := by intros; funext; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

omit [DecidableEq δ] in
theorem center_surj : Function.Surjective (center (δ := δ) (κ := κ)) := by
  classical
  intro x
  refine ⟨fun a => if h : a = 0 then 0 else x ⟨a,h⟩,?_⟩
  funext a
  simp [center,a.property]

def childMean (x : δ → Fin q) : Index δ κ → ℝ :=
  center (tensor (fun d => mean (x d)))

omit [DecidableEq δ] in
theorem childMean_eq (x : δ → Fin q) (a : Index δ κ) :
    childMean x a = (∏ d, mean (x d) (a.val d)) - ∏ d, ((a.val d).val + 1 : ℝ)⁻¹ := by
  simp [childMean,center,tensor,mean_zero]

theorem childMean_sum (hq : 0 < q) :
    ∑ x : δ → Fin q, childMean x = (0 : Index δ κ → ℝ) := by
  funext a
  simp only [Finset.sum_apply,childMean_eq,Finset.sum_sub_distrib,Pi.zero_apply]
  rw [← Fintype.prod_sum (fun d j => mean j (a.val d))]
  simp only [mean_sum hq,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,sub_self]

theorem childMean_span (hq : κ < q) :
    Submodule.span ℝ (Set.range (childMean (δ := δ) (q := q) (κ := κ))) = ⊤ := by
  haveI : Nonempty (Fin q) := ⟨⟨0,Nat.zero_lt_of_lt hq⟩⟩
  have he := tensor_span (δ := δ) mean (mean_span hq)
  rw [← LinearMap.range_eq_top.mpr (center_surj (δ := δ) (κ := κ)),← Submodule.map_top,← he,
    Submodule.map_span,← Set.range_comp]
  rfl

end
end AHT.Common.Pairing.Grid
