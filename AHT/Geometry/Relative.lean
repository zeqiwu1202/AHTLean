import AHT.Geometry.Rotate

/-! Relative Gram coordinates. L denotes Ĝ^(1/2) G^(-1/2) and N its
inverse G^(1/2) Ĝ^(-1/2). Error bounds do not involve the condition number of G. -/
noncomputable section
open ContinuousLinearMap
namespace AHT.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

structure Relative (L N : E →L[ℝ] E) (δ : ℝ) where
  U : E ≃ₗᵢ[ℝ] E
  D : E →L[ℝ] E
  R : E →L[ℝ] E
  square : D.comp D = 1 + ((adjoint L).comp L - 1)
  formula : rot U = (adjoint N).comp D
  inverse_square : N.comp (adjoint N) = R.comp R
  orthogonal : (adjoint (rot U)).comp (rot U) = 1
  left_inv : ∀ x, R (D x) = x
  right_inv : ∀ x, D (R x) = x
  transpose : N = R.comp (rot U.symm)
  factor : adjoint N = (rot U).comp R
  forward : ∀ x, U.symm (L x) = D x
  back : ∀ x, N (U x) = R x
  direct : ‖D - 1‖ ≤ δ
  inverse : ‖R - 1‖ ≤ 2*δ
  bound : ‖R‖ ≤ 2

/-- The identity G^(1/2) Ĝ^(-1) G^(1/2) = D^(-2) in relative coordinates. -/
theorem relative_inverse_square {L N D R : E →L[ℝ] E}
    (hi : L.comp N = 1) (hn : ∀ x, N (L x) = x) (he : D.comp D = (adjoint L).comp L)
    (hl : ∀ x, R (D x) = x) :
    N.comp (adjoint N) = R.comp R := by
  have hNL := congrArg (fun T => adjoint T) hi
  dsimp only at hNL
  rw [adjoint_comp,adjoint_one] at hNL
  have hcomp : (N.comp (adjoint N)).comp (D.comp D) = 1 := by
    rw [he]
    apply ContinuousLinearMap.ext
    intro x
    simp only [comp_apply]
    rw [←comp_apply (adjoint N), hNL, one_apply]
    exact hn x
  have hD : Function.Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) (Function.LeftInverse.injective hl)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hD x
  obtain ⟨z,rfl⟩ := hD y
  rw [comp_apply R,hl,hl]
  exact DFunLike.congr_fun hcomp z

theorem relative {L N : E →L[ℝ] E} {δ : ℝ} (h : ‖(adjoint L).comp L - 1‖ ≤ δ)
    (hδ : δ ≤ 1/2) (hn : ∀ x, N (L x) = x) : Nonempty (Relative L N δ) := by
  have hi : Function.Injective L := Function.LeftInverse.injective hn
  obtain ⟨D,hd,he⟩ := positive_root (isPositive_adjoint_comp_self L)
  have hsq : ‖D.comp D - 1‖ ≤ δ := he.symm ▸ h
  have hj := near_injective ((root_error hd).trans hsq |>.trans_lt (by linarith : δ < 1))
  obtain ⟨R,hr,hl⟩ := inverse_pair D hj
  have hi' : L.comp N = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) hi x
    change L z = x at hz
    rw [←hz,comp_apply,hn,one_apply]
  let V := (adjoint N).comp D
  have hV (x) : V (D x) = L x := by
    have hNL := congrArg (fun T => adjoint T) hi'
    dsimp only at hNL
    rw [adjoint_comp,adjoint_one] at hNL
    unfold V
    rw [comp_apply,←comp_apply D,he,comp_apply,←comp_apply (adjoint N),hNL,one_apply]
  have hNN := relative_inverse_square hi' hn he hl
  have horth : (adjoint V).comp V = 1 := by
    unfold V
    rw [adjoint_comp,adjoint_adjoint,adjoint_positive hd]
    apply ContinuousLinearMap.ext
    intro x
    simp only [comp_apply]
    rw [←comp_apply N,hNN,comp_apply,hl,hr,one_apply]
  have hU (x) : ‖V x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←adjoint_inner_right,←comp_apply,horth,one_apply,
      real_inner_self_eq_norm_sq]
  let W : E →ₗᵢ[ℝ] E := ⟨V.toLinearMap,hU⟩
  let U := LinearIsometryEquiv.ofSurjective W
    (LinearMap.surjective_of_injective (f := W.toLinearMap) W.injective)
  have hx (x) : U (D x) = L x := hV x
  have hback (x) : N (U x) = R x := by
    conv_lhs => rw [←hr x,hx,hn]
  have hbound := spectral_errors hd hl hsq hδ
  refine ⟨U,D,R,by rw [he,add_sub_cancel],rfl,hNN,horth,hl,hr,?_,?_,?_,hback,
    hbound.1,hbound.2,(inverse_error (hbound.1.trans hδ) hr).1⟩
  · apply ContinuousLinearMap.ext
    intro x
    change N x = R (U.symm x)
    rw [←hback,U.apply_symm_apply]
  · apply ContinuousLinearMap.ext
    intro x
    change adjoint N x = adjoint N (D (R x))
    rw [hr]
  · intro x
    rw [←hx,U.symm_apply_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem primitive_error {T S : E →L[ℝ] F} {A : F →L[ℝ] F} {B : E →L[ℝ] E}
    {δ : ℝ} (hδ : δ ≤ 1/2) (ht : ‖T-S‖ ≤ δ) (hs : ‖S‖ ≤ 1)
    (ha : ‖A-1‖ ≤ 2*δ) (hb : ‖B-1‖ ≤ 2*δ) (hn : ‖B‖ ≤ 2) :
    ‖A.comp (T.comp B) - S‖ ≤ 10*δ := by
  have h0 := (norm_nonneg _).trans ht
  have hm : ‖T‖ ≤ 3/2 := by
    have he := norm_add_le (T-S) S
    rw [sub_add_cancel] at he
    linarith
  have hk := (T.opNorm_comp_le B).trans (mul_le_mul hm hn (norm_nonneg _) (by norm_num))
  have hu := product_error T S B 1
  rw [show S.comp 1 = S from rfl] at hu
  have hv := product_error A 1 (T.comp B) S
  rw [show (1 : F →L[ℝ] F).comp S = S from rfl] at hv
  have h1 : ‖(1 : F →L[ℝ] F)‖ ≤ 1 := synth_bound (LinearIsometry.id : F →ₗᵢ[ℝ] F)
  have hx := mul_le_of_le_one_left (norm_nonneg (T.comp B - S)) h1
  linarith [mul_le_mul ha hk (norm_nonneg _) (by positivity),
    mul_le_mul ht hn (norm_nonneg _) h0, mul_le_mul hs hb (norm_nonneg _) zero_le_one]

variable {L N : E →L[ℝ] E} {M O : F →L[ℝ] F} {δ : ℝ}

theorem Relative.cross (e : Relative L N δ) (f : Relative M O δ)
    (hδ : δ ≤ 1/2) {T S : E →L[ℝ] F} (ht : ‖T - S‖ ≤ δ) (hs : ‖S‖ ≤ 1) :
    ‖rotate f.U ((adjoint O).comp (T.comp N)) e.U - S‖ ≤ 10*δ := by
  have he : N.comp (rot e.U) = e.R := ContinuousLinearMap.ext e.back
  have hf : (rot f.U.symm).comp (adjoint O) = adjoint f.R := by
    have ht' : O.comp (rot f.U) = f.R := ContinuousLinearMap.ext f.back
    rw [← ht', adjoint_comp, adjoint_rot]
  have hrot : rotate f.U ((adjoint O).comp (T.comp N)) e.U =
      (adjoint f.R).comp (T.comp e.R) := by
    rw [← he,← hf]; rfl
  have ha : ‖adjoint f.R - 1‖ ≤ 2*δ := by
    have h1 : adjoint (1 : F →L[ℝ] F) = 1 := adjoint_id
    rw [← h1, ← map_sub, adjoint.norm_map]
    exact f.inverse
  rw [hrot]
  exact primitive_error hδ ht hs ha e.inverse e.bound

theorem Relative.retained (e : Relative L N δ) (f : Relative M O δ)
    (hδ : δ ≤ 1/2) {B B' : E →ₗᵢ[ℝ] F} (h : synth B' = M.comp ((synth B).comp N)) :
    ‖synth (changeBasis f.U B' e.U) - synth B‖ ≤ 10*δ := by
  have he : N.comp (rot e.U) = e.R := ContinuousLinearMap.ext e.back
  have hf : (rot f.U.symm).comp M = f.D := ContinuousLinearMap.ext f.forward
  have hrot : synth (changeBasis f.U B' e.U) = f.D.comp ((synth B).comp e.R) := by
    rw [← he,← hf]
    change (rot f.U.symm).comp ((synth B').comp (rot e.U)) = _
    rw [h]; rfl
  have hp := (norm_nonneg _).trans f.direct
  rw [hrot]
  exact primitive_error hδ (by rw [sub_self,norm_zero]; exact hp) (synth_bound B)
    (by linarith [f.direct]) e.inverse e.bound

end AHT.Spectral
