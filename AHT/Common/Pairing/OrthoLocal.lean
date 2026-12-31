import AHT.Common.Pairing.FunctionNorm
import AHT.Common.Pairing.GramThreshold

/-! Local projection matrices in orthonormal bases of the two actual spans.
Both changes are fixed before sampling the permutation tree. -/
noncomputable section
namespace AHT.Common.Pairing
open Matrix Submodule Module
open scoped RealInnerProductSpace
variable {H G T : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {m n : ℕ}

def assemble (X : Fin n → H) : Vec n →ₗ[ℝ] H where
  toFun v := ∑ j, v j • X j
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum,mul_smul]

theorem orthogonal_lift (X : Fin n → H) :
    ∃ k : ℕ, ∃ A : Vec k →ₗ[ℝ] Vec n, (∀ v, ‖assemble X (A v)‖ = ‖v‖) ∧
      ∀ x : H, x ∈ span ℝ (Set.range X) ↔ ∃ v, assemble X (A v) = x := by
  let F := assemble X
  let b := stdOrthonormalBasis ℝ F.range
  obtain ⟨g,hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let A := g.comp b.repr.symm.toLinearEquiv.toLinearMap
  have he (v : Vec (finrank ℝ F.range)) : assemble X (A v) = (b.repr.symm v).val :=
    congrArg Subtype.val (DFunLike.congr_fun hg (b.repr.symm v))
  refine ⟨_,A,fun v => ?_,fun x => ?_⟩
  · rw [he,← Submodule.coe_norm,b.repr.symm.norm_map]
  · rw [mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨u,hu⟩
      let z : F.range := ⟨x,WithLp.toLp 2 u,hu⟩
      exact ⟨b.repr z,(he _).trans (by rw [b.repr.symm_apply_apply])⟩
    · rintro ⟨v,rfl⟩
      exact ⟨(A v).ofLp,rfl⟩

def reframe {a b : ℕ} (A : Vec a →ₗ[ℝ] Vec n) (B : Vec b →ₗ[ℝ] Vec m) :
    Mat m n →ₗ[ℝ] Mat b a where
  toFun M := (toLpLin 2 2).symm ((LinearMap.adjoint B).comp ((M.toLpLin 2 2).comp A))
  map_add' x y := by simp [LinearMap.add_comp,LinearMap.comp_add]
  map_smul' c y := by simp [LinearMap.smul_comp,LinearMap.comp_smul]

theorem reframe_inner {a b : ℕ} (A : Vec a →ₗ[ℝ] Vec n) (B : Vec b →ₗ[ℝ] Vec m)
    (N : Mat m n) (x : Vec a) (y : Vec b) :
    ⟪(reframe A B N).toLpLin 2 2 x,y⟫ = ⟪N.toLpLin 2 2 (A x),B y⟫ := by
  simp [reframe,LinearMap.adjoint_inner_left]

theorem lift_injective (N : Mat m n) :
    Function.Injective N.mulVec ↔ Function.Injective (N.toLpLin 2 2) := by
  constructor
  · intro h x y he
    exact congrArg (WithLp.toLp 2) (h (congrArg WithLp.ofLp he))
  · intro h x y he
    exact congrArg WithLp.ofLp (h (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y)
      (congrArg (WithLp.toLp 2) he))

def OrthoChart.Lower {N : T → Mat m n} (C : OrthoChart N) (t : T) (b : ℝ) :=
  ∀ v : Vec C.cols, b * ‖v‖ ≤ ‖(C.change (N t)).toLpLin 2 2 v‖

set_option maxHeartbeats 600000 in
theorem orthogonal_chart (X : Fin n → H) (Y : Fin m → G) (L : T → H →L[ℝ] G)
    (N : T → Mat m n) (h : ∀ t i j, N t i j = ⟪L t (X j),Y i⟫) (hc : ∀ t, ‖L t‖ ≤ 1) :
    ∃ C : OrthoChart N, ∀ t b, 0 < b → C.Lower t b →
    ∀ x ∈ span ℝ (Set.range X), ∃ y ∈ span ℝ (Set.range Y),
      ‖y‖ ≤ ‖x‖ ∧ b * ‖x‖^2 ≤ ⟪L t x,y⟫ := by
  obtain ⟨a,A,ha,hx⟩ := orthogonal_lift X
  obtain ⟨d,B,hb,hy⟩ := orthogonal_lift Y
  let M := fun t => (reframe A B (N t)).toLpLin 2 2
  have he (t) (v : Vec a) (w : Vec d) :
      ⟪M t v,w⟫ = ⟪L t (assemble X (A v)),assemble Y (B w)⟫ :=
    (reframe_inner A B _ _ _).trans (form_coefficients _ _ _ _ (h t) _ _).symm
  have hr (t) (ht : Function.Injective (N t).mulVec) :
      Function.Injective (reframe A B (N t)).mulVec := by
    rw [lift_injective,injective_iff_map_eq_zero]
    intro v hv
    let w := (N t).toLpLin 2 2 (A v)
    obtain ⟨z,hz⟩ := (hy (assemble Y w)).mp
      ((mem_span_range_iff_exists_fun ℝ).mpr ⟨w.ofLp,rfl⟩)
    have hw : ⟪w,w⟫ = 0 := by
      rw [← form_coefficients _ _ _ _ (h t) (A v) w]
      change ⟪L t (assemble X (A v)),assemble Y w⟫ = 0
      rw [← hz,← he,show M t v = 0 from hv,inner_zero_left]
    have hzero : A v = 0 := (lift_injective _ |>.mp ht)
      ((inner_self_eq_zero.mp hw).trans (map_zero _).symm)
    exact norm_eq_zero.mp ((ha v).symm.trans (by rw [hzero,map_zero,norm_zero]))
  have hcon (t) (v : Vec a) : ‖M t v‖ ≤ ‖v‖ := by
    have hh := real_inner_le_norm (L t (assemble X (A v))) (assemble Y (B (M t v)))
    rw [← he,real_inner_self_eq_norm_sq,hb] at hh
    have hi := (L t).le_of_opNorm_le (hc t) (assemble X (A v))
    rw [one_mul,ha] at hi
    nlinarith [norm_nonneg (M t v), norm_nonneg v]
  refine ⟨⟨d,a,reframe A B,hr,hcon⟩,fun t b hp hm x hx' => ?_⟩
  obtain ⟨v,rfl⟩ := (hx _).mp hx'
  by_cases hv : v = 0
  · exact ⟨0,zero_mem _,by simp [hv]⟩
  let w := M t v
  have hv' := norm_pos_iff.mpr hv
  have hbw : b * ‖v‖ ≤ ‖w‖ := hm v
  have hw : 0 < ‖w‖ := (mul_pos hp hv').trans_le hbw
  let r := ‖v‖/‖w‖
  refine ⟨assemble Y (B (r • w)), (hy _).mpr ⟨_,rfl⟩,?_,?_⟩
  · rw [ha,hb,norm_smul,Real.norm_of_nonneg (show 0 ≤ r from div_nonneg hv'.le hw.le)]
    exact (div_mul_cancel₀ _ hw.ne').le
  · rw [← he,ha,real_inner_smul_right,real_inner_self_eq_norm_sq]
    change b * ‖v‖^2 ≤ ‖v‖ / ‖w‖ * ‖w‖^2
    rw [sq ‖w‖,← mul_assoc,div_mul_cancel₀ _ hw.ne']
    nlinarith [mul_le_mul_of_nonneg_left hbw hv'.le]
end AHT.Common.Pairing
