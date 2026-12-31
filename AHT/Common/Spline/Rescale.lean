import AHT.Common.Spline.Dilation

/-! Normalization, support and coarse-grid annihilation of scaled details. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule

namespace Detail
variable (u : Detail κ j)

theorem off {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : u.f x = 0 := by
  by_cases h : 1 ≤ x
  · exact u.right x h
  exact u.left x (by by_contra! ht; exact hx ⟨by linarith,le_of_not_ge h⟩)

theorem inner_scale (g : C(ℝ,ℝ)) {a : ℝ} (ha : 1 ≤ a) :
    ⟪rep g,rep (scale a u.f)⟫ = a⁻¹ * ⟪rep (scale a⁻¹ g),rep u.f⟫ := by
  have hp : 0 < a := one_pos.trans_le ha
  rw [inner_eq,inner_eq]
  have h₁ : ∀ x ∉ Icc (0:ℝ) 1, g x * scale a u.f x = 0 := by
    intro x hx
    change g x * u.f (a*x) = 0
    rw [u.off,mul_zero]
    rintro ⟨hl,hr⟩
    have hn := nonneg_of_mul_nonneg_right hl hp
    exact hx ⟨hn,(le_mul_of_one_le_left hn ha).trans hr⟩
  have h₂ : ∀ x ∉ Icc (0:ℝ) 1, scale a⁻¹ g x * u.f x = 0 :=
    fun _ hx => by rw [u.off hx,mul_zero]
  rw [unitLaw,setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  have he := Measure.integral_comp_mul_left (fun x => g (a⁻¹ * x) * u.f x) a
  simp only [inv_mul_cancel_left₀ hp.ne',abs_of_pos (inv_pos.mpr hp),smul_eq_mul] at he
  exact he

def dilate (q : ℕ) := Real.sqrt ((2:ℝ)^q) • scale ((2:ℝ)^q) u.f

theorem dilate_unit (q : ℕ) : ‖rep (u.dilate q)‖ = 1 := by
  let a := (2:ℝ)^q
  have hp : 0 < a := by unfold a; positivity
  have hc : 1 ≤ a := one_le_pow₀ (by norm_num)
  have he : scale a⁻¹ (scale a u.f) = u.f := by
    ext x
    change u.f (a*(a⁻¹*x)) = u.f x
    rw [mul_inv_cancel_left₀ hp.ne']
  apply (sq_eq_sq₀ (norm_nonneg _) one_pos.le).mp
  change ‖rep (Real.sqrt a • scale a u.f)‖^2 = _
  rw [map_smul,norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hp.le,← real_inner_self_eq_norm_sq,u.inner_scale _ hc,he,
    real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one,mul_inv_cancel₀ hp.ne']

theorem dilate_coarse [NeZero κ] (q : ℕ) :
    rep (u.dilate q) ∈ (spline κ (q+j))ᗮ := by
  rw [dilate,map_smul]
  apply smul_mem
  apply (mem_orthogonal _ _).mpr
  intro x hx
  rw [spline,← image_raw] at hx
  obtain ⟨f,hf,rfl⟩ := hx
  rw [u.inner_scale _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)),
    (mem_orthogonal _ _).mp u.coarse _ (scale_down q hf),mul_zero]

theorem dilate_fine [NeZero κ] (q : ℕ) : rep (u.dilate q) ∈ spline κ (q+j+1) := by
  rw [dilate,map_smul,add_assoc]
  apply smul_mem
  obtain ⟨c,hc⟩ := u.fine
  have h := spline_of_raw (scale_up q hc)
  rw [map_add,map_smul,map_add,map_smul] at h
  have he : rep (scale (2^q) (trunc κ 1)) ∈ spline κ (q+(j+1)) := by
    rw [scale_trunc (by positivity),map_smul]
    apply smul_mem
    by_cases hq : q = 0
    · have hz : rep (trunc κ 1) = rep 0 := embed_eq _ _ _ (fun _ hx => trunc_left hx.2)
      rw [hq,pow_zero,div_one,hz,map_zero]
      exact zero_mem _
    have hi : (2:ℕ)^(j+1) ∈ Ioo (0:ℕ) (2^(q+(j+1))) :=
      ⟨by positivity,Nat.pow_lt_pow_right (by decide) (by omega)⟩
    have ht : 1/(2:ℝ)^q = grid (q+(j+1)) (2^(j+1)) := by
      rw [grid,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) q]
      field_simp
    rw [ht]
    exact spline_of_raw (raw_grid _ hi)
  simpa only [add_sub_cancel_right] using sub_mem h (smul_mem _ c he)

theorem support {q : ℕ} {x : ℝ} (hx : u.dilate q x ≠ 0) :
    (1:ℝ)/2 < 2^q*x ∧ 2^q*x < 1 := by
  have hh : u.f (2^q*x) ≠ 0 := fun h => hx (by
    change _ * u.f _ = 0
    rw [h,mul_zero])
  exact ⟨lt_of_not_ge (fun h => hh (u.left _ h)),lt_of_not_ge (fun h => hh (u.right _ h))⟩

end Detail
end AHT.Common.Spline
