import Mathlib.Analysis.InnerProductSpace.Positive
import AHT.UpperBound.RowSpace

/-! Positive square roots over real Euclidean spaces. -/
noncomputable section
open ContinuousLinearMap InnerProductSpace Real
namespace AHT.Spectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem positive_root {T : E →L[ℝ] E} (h : T.IsPositive) :
    ∃ D : E →L[ℝ] E, D.IsPositive ∧ D.comp D = T := by
  classical
  let b := h.isSymmetric.eigenvectorBasis rfl
  let l := h.isSymmetric.eigenvalues rfl
  let u (i : Fin (Module.finrank ℝ E)) := √(√(l i)) • b i
  let D := ∑ i, rankOne ℝ (u i) (u i)
  refine ⟨D, isPositive_sum _ (fun _ _ => isPositive_rankOne_self _), ?_⟩
  have he (i) : D (b i) = √(l i) • b i := by
    simp only [D, sum_apply, rankOne_apply, u, real_inner_smul_left, b.inner_eq_ite,
      mul_ite, ite_mul, zero_mul, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, smul_smul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have ht (i) : D (D (b i)) = T (b i) := by
    rw [he, map_smul, he, smul_smul, Real.mul_self_sqrt (h.toLinearMap.nonneg_eigenvalues rfl i)]
    exact (h.isSymmetric.apply_eigenvectorBasis rfl i).symm
  apply ContinuousLinearMap.ext
  intro x
  rw [← b.sum_repr x, comp_apply, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, map_smul, ht]

omit [FiniteDimensional ℝ E] in
theorem root_error {D : E →L[ℝ] E} (h : D.IsPositive) :
    ‖D - 1‖ ≤ ‖D.comp D - 1‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hx (y : E) : ‖y‖ ≤ ‖D y + y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real]
    linarith [h.inner_nonneg_left y, sq_nonneg ‖D y‖]
  refine (hx _).trans ?_
  rw [sub_apply, one_apply, map_sub, sub_add_sub_cancel]
  exact (D.comp D - 1).le_opNorm x

theorem adjoint_positive {D : E →L[ℝ] E} (h : D.IsPositive) :
    adjoint D = D := h.isSelfAdjoint.star_eq

theorem root_norm {D : E →L[ℝ] E} (h : D.IsPositive) (x : E) :
    ‖D x‖^2 = inner ℝ x (D (D x)) := by
  rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_right D x (D x)]
  rw [adjoint_positive h]

/-- Uniqueness of the positive square root of a nonsingular Gram matrix. -/
theorem root_unique {D R : E →L[ℝ] E} (hd : D.IsPositive) (hr : R.IsPositive)
    (hi : Function.Injective R) (he : D.comp D = R.comp R) : D = R := by
  classical
  let b := hd.isSymmetric.eigenvectorBasis rfl
  let l := hd.isSymmetric.eigenvalues rfl
  have hb (i) : D (b i) = l i • b i := hd.isSymmetric.apply_eigenvectorBasis rfl i
  have eq (i) : D (b i) = R (b i) := by
    let y := D (b i) - R (b i)
    have hv : R y = -(l i) • y := by
      unfold y
      rw [map_sub,←comp_apply R R,←he,comp_apply,hb,map_smul,map_smul,hb,neg_smul,smul_sub]
      abel
    have hp : 0 ≤ l i := hd.toLinearMap.nonneg_eigenvalues rfl i
    have hz : ‖R y‖^2 ≤ 0 := by
      rw [root_norm hr, hv, map_smul,real_inner_smul_right]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (hr.inner_nonneg_right y)
    exact sub_eq_zero.mp (hi ((norm_eq_zero.mp (by nlinarith [norm_nonneg (R y)] :
      ‖R y‖ = 0)).trans (map_zero R).symm))
  apply ContinuousLinearMap.ext
  intro x
  rw [← b.sum_repr x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,eq]

/-- Scalar estimates at t = λ²−1, where λ is an eigenvalue of D. -/
theorem scalar_factors {l δ : ℝ} (hl : 0 ≤ l) (he : |l^2-1| ≤ δ) (hd : δ ≤ 1/2) :
    |l-1| ≤ δ ∧ |l⁻¹-1| ≤ 2*δ := by
  have hv := abs_le.mp he
  have hm : 1/2 ≤ l := by nlinarith
  have hp : 0 < l := by linarith
  have ht : |l-1| ≤ δ := by
    rw [show l^2-1 = (l-1)*(l+1) by ring,abs_mul,abs_of_pos (by linarith : 0 < l+1)] at he
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ l+1)).trans he
  refine ⟨ht,?_⟩
  rw [←one_div,div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm,div_le_iff₀ hp]
  nlinarith [abs_nonneg (l-1)]

theorem spectral_errors {D R : E →L[ℝ] E} {δ : ℝ} (hd : D.IsPositive)
    (hr : ∀ x, R (D x) = x) (h : ‖D.comp D - 1‖ ≤ δ) (hδ : δ ≤ 1/2) :
    ‖D - 1‖ ≤ δ ∧ ‖R - 1‖ ≤ 2*δ := by
  classical
  let b := hd.isSymmetric.eigenvectorBasis rfl
  let l := hd.isSymmetric.eigenvalues rfl
  have hb (i) : D (b i) = l i • b i := hd.isSymmetric.apply_eigenvectorBasis rfl i
  have hp := (norm_nonneg _).trans h
  have hs (i) : |l i - 1| ≤ δ ∧ |(l i)⁻¹ - 1| ≤ 2*δ := by
    apply scalar_factors (hd.toLinearMap.nonneg_eigenvalues rfl i) _ hδ
    have ha := (D.comp D - 1).le_opNorm (b i)
    rw [sub_apply,one_apply,comp_apply,hb,map_smul,hb,smul_smul,←pow_two,
      show (l i)^2 • b i - b i = ((l i)^2-1) • b i by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one,mul_one] at ha
    exact ha.trans h
  have coeff (i) (x) : inner ℝ (b i) (D x) = l i * inner ℝ (b i) x := by
    rw [← adjoint_inner_left D,adjoint_positive hd,hb,real_inner_smul_left]
  have hi (i) : l i ≠ 0 := by
    intro he
    have hh := hr (b i)
    rw [hb,he,zero_smul,map_zero] at hh
    have hn := b.norm_eq_one i
    rw [← hh,norm_zero] at hn
    norm_num at hn
  have inv (i) (x) : inner ℝ (b i) (R x) = (l i)⁻¹ * inner ℝ (b i) x := by
    have hj : Function.Injective D := Function.LeftInverse.injective hr
    obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective (f := D.toLinearMap) hj x
    change inner ℝ _ (R (D y)) = _ * inner ℝ _ (D y)
    rw [hr,coeff,inv_mul_cancel_left₀ (hi i)]
  have aux (T : E →L[ℝ] E) (a : Fin (Module.finrank ℝ E) → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hT : ∀ i x, inner ℝ (b i) (T x) = a i * inner ℝ (b i) x)
      (ha : ∀ i, |a i-1| ≤ c) : ‖T-1‖ ≤ c := by
    apply opNorm_le_bound _ hc
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [← b.sum_sq_norm_inner_right,mul_pow,←b.sum_sq_norm_inner_right x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [sub_apply,one_apply,inner_sub_right,hT,←sub_one_mul,norm_mul,Real.norm_eq_abs (a i-1),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i) _) (sq_nonneg _)
  exact ⟨aux D l δ hp coeff (fun i => (hs i).1),
    aux R _ _ (by positivity : 0 ≤ 2*δ) inv (fun i => (hs i).2)⟩

theorem inverse_pair (D : E →L[ℝ] E) (hi : Function.Injective D) :
    ∃ R : E →L[ℝ] E, (∀ x, D (R x) = x) ∧ (∀ x, R (D x) = x) := by
  let A := LinearEquiv.ofBijective D.toLinearMap ⟨hi, LinearMap.surjective_of_injective hi⟩
  exact ⟨LinearMap.toContinuousLinearMap A.symm.toLinearMap, A.apply_symm_apply,
    A.symm_apply_apply⟩

omit [FiniteDimensional ℝ E] in
theorem near_injective {D : E →L[ℝ] E} (h : ‖D-1‖ < 1) : Function.Injective D := by
  intro x y he
  by_contra hxy
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ht := ((D-1).le_opNorm (x-y)).trans_lt (mul_lt_of_lt_one_left hp h)
  rw [sub_apply, one_apply, map_sub, he, sub_self, zero_sub, norm_neg] at ht
  exact lt_irrefl _ ht

omit [FiniteDimensional ℝ E] in
theorem inverse_error {D R : E →L[ℝ] E} (h : ‖D-1‖ ≤ 1/2) (hr : ∀ x, D (R x) = x) :
    ‖R‖ ≤ 2 ∧ ‖R-1‖ ≤ 2 * ‖D-1‖ := by
  have hb (x : E) : ‖R x - x‖ ≤ ‖D-1‖ * ‖R x‖ := by
    have he := (D-1).le_opNorm (R x)
    rwa [sub_apply, one_apply, hr, norm_sub_rev] at he
  have hn : ‖R‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    have ht := norm_add_le (R x - x) x
    rw [sub_add_cancel] at ht
    linarith [hb x, mul_le_mul_of_nonneg_right h (norm_nonneg (R x))]
  refine ⟨hn, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  rw [sub_apply, one_apply, mul_comm 2, mul_assoc]
  exact (hb x).trans (mul_le_mul_of_nonneg_left ((R.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _))

end AHT.Spectral
