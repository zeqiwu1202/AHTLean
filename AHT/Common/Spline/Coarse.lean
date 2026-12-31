import AHT.Common.Spline.Detail

/-! Orthogonality to the entire coarse grid from tests on one half.
The number of constraints is bounded without asserting independence. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule

theorem inner_eq (f g : C(ℝ,ℝ)) :
    ⟪rep f,rep g⟫ = ∫ x, f x * g x ∂unitLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(rep f) =ᵐ[unitLaw] f := embed_ae _ _
  have hg : ⇑(rep g) =ᵐ[unitLaw] g := embed_ae _ _
  filter_upwards [hf,hg] with x hx hy
  rw [Real.inner_apply,hx,hy]

theorem half_inner {f : C(ℝ,ℝ)} (h : ∀ x ≤ (1:ℝ)/2, f x = 0) {a : ℝ} (ha : a ≤ 1/2) :
    ⟪rep (trunc κ a),rep f⟫ = ⟪rep (shifted κ a),rep f⟫ := by
  rw [inner_eq,inner_eq]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ≤ 1/2
  · rw [h x hx,mul_zero,mul_zero]
  · rw [trunc_right (ha.trans (le_of_not_ge hx))]
    rfl

theorem half_orth {f : C(ℝ,ℝ)} (h : ∀ x ≤ (1:ℝ)/2, f x = 0)
    (hp : ∀ i ≤ κ, ⟪rep (power i),rep f⟫ = 0)
    (ht : ∀ i : Fin (2^j), 0 < i.val → ⟪rep (trunc κ (center j i)),rep f⟫ = 0) :
    rep f ∈ (spline κ (j+1))ᗮ := by
  let U := (ℝ ∙ rep f)ᗮ
  have hp' (i) (hi : i ≤ κ) : rep (power i) ∈ U :=
    mem_orthogonal_singleton_iff_inner_left.mpr (hp i hi)
  have he : spline κ (j+1) ≤ U := by
    apply spline_span hp'
    intro i hi
    rw [mem_Ioo,pow_succ] at hi
    by_cases hh : i ≤ 2^j
    · have ha : grid (j+1) i ≤ (1:ℝ)/2 := by
        rw [grid,div_le_iff₀ (by positivity),pow_succ]
        have : (i:ℝ) ≤ 2^j := by exact_mod_cast hh
        linarith
      unfold U
      rw [mem_orthogonal_singleton_iff_inner_left,half_inner h ha]
      exact mem_orthogonal_singleton_iff_inner_left.mp (shifted_mem hp' _)
    · let a : Fin (2^j) := ⟨i-2^j,by omega⟩
      have ha : i = offset j a := by unfold offset a; simp; omega
      rw [ha]
      exact mem_orthogonal_singleton_iff_inner_left.mpr (ht a (by unfold a; simp; omega))
  exact (mem_orthogonal _ _).mpr fun x hx => mem_orthogonal_singleton_iff_inner_left.mp (he hx)

def interior (j : ℕ) (i : Fin (2^j-1)) : Fin (2^j) := ⟨i.val+1,by omega⟩

def constraints (κ j : ℕ) :
    Vec (2^(j+1)) →ₗ[ℝ] (Vec κ × Vec (κ+1) × Vec (2^j-1)) where
  toFun b := (endTerms κ (j+1) b,
    fun i => ⟪rep (power i),rep (combination κ (j+1) b)⟫,
    fun i => ⟪rep (trunc κ (center j (interior j i))),rep (combination κ (j+1) b)⟫)
  map_add' a b := by ext <;> simp [inner_add_right]
  map_smul' c a := by ext <;> simp [real_inner_smul_right]

theorem solution (κ j : ℕ) (hj : 2*κ < 2^j) :
    ∃ b, constraints κ j b = 0 ∧ b ≠ 0 := by
  apply exists_mem_ne_zero_of_ne_bot (p := (constraints κ j).ker)
  apply LinearMap.ker_ne_bot_of_finrank_lt
  simp only [Vec,finrank_prod,finrank_pi,Fintype.card_fin,pow_succ]
  omega

structure Detail (κ h : ℕ) where
  f : C(ℝ,ℝ)
  unit : ‖rep f‖ = 1
  fine : ∃ c : ℝ, f + c • trunc κ 1 ∈ gridSpace κ (h+1)
  coarse : rep f ∈ (spline κ h)ᗮ
  left : ∀ x ≤ (1:ℝ)/2, f x = 0
  right : ∀ x ≥ (1:ℝ), f x = 0

theorem detail_exists (κ j : ℕ) [NeZero κ] (hj : 2*κ < 2^j) :
    Nonempty (Detail κ (j+1)) := by
  obtain ⟨b,he,hb⟩ := solution κ j hj
  let g := extension κ (j+1) b
  have hrep : rep g = rep (combination κ (j+1) b) := extension_rep _
  have hg : rep g ≠ 0 := hrep.trans_ne (combo_nonzero hb)
  have hz : rep g ∈ (spline κ (j+1))ᗮ := by
    rw [hrep]
    apply half_orth (fun _ hx => combo_left hx b)
    · intro i hi
      exact congrArg (fun y => y.2.1 ⟨i,Nat.lt_succ_of_le hi⟩) he
    · intro i hi
      let a : Fin (2^j-1) := ⟨i.val-1,by omega⟩
      have ha : i = interior j a := Fin.ext (Nat.sub_add_cancel hi).symm
      rw [ha]
      exact congrArg (fun y => y.2.2 a) he
  refine ⟨⟨‖rep g‖⁻¹ • g,?_,?_,?_,?_,?_⟩⟩
  · rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  · refine ⟨‖rep g‖⁻¹ * ∑ i, b i,?_⟩
    rw [← smul_smul,← smul_add]
    apply smul_mem
    unfold g extension
    rw [sub_add_cancel]
    exact combo_mem b
  · rw [map_smul]
    exact Submodule.smul_mem _ _ hz
  · intro x hx
    have hx' : x ≤ 1 := by linarith
    have h : g x = 0 := by
      unfold g
      rw [extension,ContinuousMap.sub_apply,
        combo_left hx,ContinuousMap.smul_apply,trunc_left hx',smul_zero,sub_zero]
    rw [ContinuousMap.smul_apply,h,smul_zero]
  · intro x hx
    rw [ContinuousMap.smul_apply,show g x = 0 from combo_right hx (congrArg Prod.fst he),smul_zero]

end AHT.Common.Spline
