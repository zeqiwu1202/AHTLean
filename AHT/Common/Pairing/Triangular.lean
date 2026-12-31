import AHT.Common.Pairing.Offsets

/-! # Triangular child transformations -/

namespace AHT.Common.Pairing
noncomputable section

open Matrix

variable {ι U V : Type}

/-- The centering constants do not affect any nonconstant monomial's
leading term. Only lower total degrees can appear off its diagonal. -/
structure Triangular (L : ι → Matrix U U ℝ) where
  degree : U → ℕ
  scale : U → ℝ
  pos : ∀ u, 0 < scale u
  lt : ∀ u, scale u < 1
  diag : ∀ i u, L i u u = scale u
  lower : ∀ i u v, u ≠ v → degree u ≤ degree v → L i u v = 0

theorem injective_by_degree (D : U → V → ℕ)
    (L : Matrix U V ℝ →ₗ[ℝ] Matrix U V ℝ)
    (h : ∀ z i j, (∀ a b, D a b < D i j → z a b = 0) → L z i j = 0 → z i j = 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have he (n : ℕ) : ∀ i j, D i j < n → z i j = 0 := by
    induction n with
    | zero => intro i j hj; omega
    | succ n ih =>
      intro i j hij
      exact h z i j (fun a b hab => ih a b (by omega)) (by rw [hz]; rfl)
  ext i j
  exact he (D i j+1) i j (Nat.lt_succ_self _)

variable [Fintype ι] [Fintype U] [Fintype V] (X : ι → Matrix V V ℝ) (Y : ι → Matrix U U ℝ)

def childPart (σ : Equiv.Perm ι) (i : ι) :
    Matrix U V ℝ →ₗ[ℝ] Matrix U V ℝ where
  toFun z := (Fintype.card ι : ℝ)⁻¹ • (Y (σ i) * z * (X i)ᵀ)
  map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm]; rfl

variable (hx : Triangular X) (hy : Triangular Y)

theorem childPart_diag (σ : Equiv.Perm ι) (i : ι) (z : Matrix U V ℝ) (a : U) (b : V)
    (h : ∀ u v, hy.degree u + hx.degree v < hy.degree a + hx.degree b → z u v = 0) :
    childPart X Y σ i z a b =
      (Fintype.card ι : ℝ)⁻¹ * (hy.scale a * hx.scale b * z a b) := by
  classical
  change ((Fintype.card ι : ℝ)⁻¹ • (Y (σ i) * z * (X i)ᵀ)) a b = _
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single b]
  · rw [Matrix.transpose_apply,hx.diag,Matrix.mul_apply,Finset.sum_eq_single a]
    · rw [hy.diag]; ring
    · intro u _ hu
      by_cases h' : hy.degree a ≤ hy.degree u
      · rw [hy.lower _ _ _ hu.symm h',zero_mul]
      · rw [h u b (by omega),mul_zero]
    · simp
  · intro v _ hv
    rw [Matrix.transpose_apply]
    by_cases h' : hx.degree b ≤ hx.degree v
    · rw [hx.lower _ _ _ hv.symm h',mul_zero]
    · rw [Matrix.mul_apply]
      have he : ∑ u, Y (σ i) a u * z u v = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        by_cases hh : hy.degree u ≤ hy.degree a
        · rw [h u v (by omega),mul_zero]
        · rw [hy.lower _ _ _ (by rintro rfl; exact hh le_rfl) (by omega),zero_mul]
      rw [he,zero_mul]
  · simp

variable [Nonempty ι]

include hx hy in
theorem childPart_surjective (σ : Equiv.Perm ι) (i : ι) :
    Function.Surjective (childPart X Y σ i) := by
  apply LinearMap.surjective_of_injective
  apply injective_by_degree (fun a b => hy.degree a + hx.degree b)
  intro z a b h hz
  rw [childPart_diag X Y hx hy σ i z a b h] at hz
  have hp : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (inv_pos.mpr hp).ne')).resolve_left
    (mul_pos (hy.pos a) (hx.pos b)).ne'

include hx hy in
theorem residual_injective [DecidableEq ι]
    {Z : Tree ι (Equiv.Perm ι) → Matrix U V ℝ} (R : Tree.Recurrence Z)
    (hp : R.part = childPart X Y) : Function.Injective R.residual := by
  apply injective_by_degree (fun a b => hy.degree a + hx.degree b)
  intro z a b h hz
  have he (σ : Equiv.Perm ι) :
      (∑ i, childPart X Y σ i z) a b = hy.scale a * hx.scale b * z a b := by
    have hb : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [Matrix.sum_apply,childPart_diag X Y hx hy σ _ z a b h,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_inv_cancel_left₀ hb]
  rw [Tree.Recurrence.residual_apply,hp] at hz
  simp only [Matrix.sum_apply,Matrix.sub_apply] at hz
  simp only [Matrix.sum_apply] at he
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  have hb : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have ht := (mul_eq_zero.mp hz).resolve_left hb
  have hl : hy.scale a * hx.scale b < 1 :=
    (mul_lt_of_lt_one_right (hy.pos a) (hx.lt b)).trans (hy.lt a)
  rw [← one_sub_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (sub_pos.mpr hl).ne'

end
end AHT.Common.Pairing
