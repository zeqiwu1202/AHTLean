import AHT.Common.Pairing.Binomial

/-! # Tensor-product rescaling as an affine map on centered monomials -/

namespace AHT.Common.Pairing.Grid
noncomputable section

variable {δ : Type} [Fintype δ] {q κ : ℕ}

def rescale (j : δ → Fin q) (t : δ → ℝ) (d : δ) := ((j d).val + t d) / (q : ℝ)

def basis (t : δ → ℝ) (a : Index δ κ) :=
  (∏ d, t d ^ (a.val d).val) - ∏ d, ((a.val d).val + 1 : ℝ)⁻¹

def childMatrix (j : δ → Fin q) : Matrix (Index δ κ) (Index δ κ) ℝ :=
  Matrix.of fun a b => ∏ d, entry (j d) (a.val d) (b.val d).val

variable [DecidableEq δ]

theorem sum_nonconstant (f : (δ → Fin (κ+1)) → ℝ) (h0 : f 0 = 0) :
    ∑ b : Index δ κ, f b = ∑ b, f b := by
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ 0),h0,add_zero]
  exact ((Finset.univ.erase 0).sum_subtype (p := fun b => b ≠ 0) (by simp) f).symm

theorem expansion (j : δ → Fin q) (t : δ → ℝ) (a : Index δ κ) :
    basis (rescale j t) a =
      childMean j a + ∑ b, childMatrix j a b * basis t b := by
  let C := fun (d : δ) (k : Fin (κ+1)) => entry (j d) (a.val d) k.val
  let f := fun b : δ → Fin (κ+1) => (∏ d, C d (b d)) *
    ((∏ d, t d ^ (b d).val) - ∏ d, ((b d).val+1:ℝ)⁻¹)
  have h0 : f 0 = 0 := by simp [f]
  have he : ∑ b : Index δ κ, childMatrix j a b * basis t b = ∑ b, f b :=
    sum_nonconstant f h0
  rw [he,childMean_eq]
  have hx : ∑ b, f b = (∏ d, (rescale j t d)^(a.val d).val) -
      ∏ d, mean (j d) (a.val d) := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun d k => C d k * t d ^ k.val),
      ← Fintype.prod_sum (fun d k => C d k * ((k.val:ℝ)+1)⁻¹)]
    simp only [C,eval_entry,mean_entry,rescale]
  rw [hx,basis]
  ring

def totalDegree (a : Index δ κ) := ∑ d, (a.val d).val

omit [DecidableEq δ] in
theorem totalDegree_pos (a : Index δ κ) : 0 < totalDegree a := by
  obtain ⟨d,hd⟩ := Function.ne_iff.mp a.property
  have hp : 0 < (a.val d).val := Nat.pos_of_ne_zero (fun h => hd (Fin.ext h))
  exact hp.trans_le (Finset.single_le_sum (f := fun i => (a.val i).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))

omit [DecidableEq δ] in
theorem triangular_lower (j : δ → Fin q) (a b : Index δ κ) (hne : a ≠ b)
    (h : totalDegree a ≤ totalDegree b) : childMatrix j a b = 0 := by
  have he : ∃ d, (a.val d).val < (b.val d).val := by
    by_contra! hh
    obtain ⟨d,hd⟩ := Function.ne_iff.mp (mt Subtype.ext hne : a.val ≠ b.val)
    exact (not_lt.mpr h) (Finset.sum_lt_sum (fun i _ => hh i)
      ⟨d,Finset.mem_univ _,lt_of_le_of_ne (hh d) (fun he => hd (Fin.ext he.symm))⟩)
  obtain ⟨d,hd⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ d) (entry_gt _ _ _ hd)

omit [DecidableEq δ] in
def triangular {ι : Type} (j : ι → δ → Fin q) (hq : 1 < q) :
    Triangular (fun i => childMatrix (κ := κ) (j i)) where
  degree := totalDegree
  scale := fun a => ((q:ℝ)^totalDegree a)⁻¹
  pos a := inv_pos.mpr (pow_pos (by exact_mod_cast Nat.zero_lt_of_lt hq) _)
  lt a := inv_lt_one_of_one_lt₀
    (one_lt_pow₀ (show (1:ℝ) < q by exact_mod_cast hq) (totalDegree_pos a).ne')
  diag i a := by
    simp only [childMatrix,Matrix.of_apply,entry_self,Finset.prod_inv_distrib,
      ← Finset.prod_pow_eq_pow_sum,totalDegree]
  lower i := triangular_lower _

end
end AHT.Common.Pairing.Grid
