import AHT.Common.Geometry.Attenuation

/-! The operator is invertible on every complete finite weight level, even
when its inverse on the full Hilbert space would be unbounded. -/
noncomputable section
open ContinuousLinearMap Module Filter Topology
open scoped RealInnerProductSpace
namespace AHT.Common.Geometry
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]

namespace Damping
variable (d : Damping H)

theorem eigen (i : ℕ) : d.op (d.φ i) = d.r i • d.φ i := by
  change d.applyD _ = _
  unfold applyD
  rw [tsum_eq_single i]
  · rw [coeff,real_inner_self_eq_norm_sq,d.orth.norm_eq_one,one_pow,mul_one,sub_smul,one_smul]
    abel
  · intro j h
    rw [coeff,d.orth.inner_eq_zero h,mul_zero,zero_smul]

theorem fixed {x : H} (h : ∀ i, ⟪d.φ i,x⟫ = 0) : d.op x = x := by
  change d.applyD x = x
  simp [applyD,coeff,h]

theorem vanish (T : H →L[ℝ] L) (h : ∀ i, T (d.φ i) = 0) : T.comp d.op = T := by
  ext x
  change T (d.applyD x) = _
  rw [applyD,map_sub,T.map_tsum (d.series x)]
  simp [h]

theorem spectral (x : H) (i : ℕ) : ⟪d.φ i,d.op x⟫ = d.r i * ⟪d.φ i,x⟫ := by
  let T := innerSL ℝ (d.φ i)
  change T (d.applyD x) = _
  rw [applyD,map_sub,T.map_tsum (d.series x),tsum_eq_single i]
  · change ⟪d.φ i,x⟫ - ⟪d.φ i,d.coeff x i • d.φ i⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,d.orth.norm_eq_one,coeff]
    ring
  · intro j h
    change ⟪d.φ i,d.coeff x j • d.φ j⟫ = _
    rw [real_inner_smul_right,d.orth.inner_eq_zero (Ne.symm h),mul_zero]

theorem injective : Function.Injective d.op := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  refine (d.fixed ?_).symm.trans hx
  intro i
  exact (mul_eq_zero.mp (by rw [← d.spectral,hx,inner_zero_right] :
    d.r i * ⟪d.φ i,x⟫ = 0)).resolve_left (d.pos i).ne'

variable {U : Submodule ℝ H} [FiniteDimensional ℝ U]

theorem maps {x : H} (hx : x ∈ U) (h : ∀ i, ⟪d.φ i,x⟫ ≠ 0 → d.φ i ∈ U) :
    d.op x ∈ U := by
  refine U.closed_of_finiteDimensional.mem_of_tendsto (d.limit x)
    (Eventually.of_forall fun s => U.sub_mem hx (U.sum_mem fun i _ => ?_))
  by_cases hi : ⟪d.φ i,x⟫ = 0
  · simp [coeff,hi]
  · exact U.smul_mem _ (h i hi)

theorem onto (h : ∀ x ∈ U, ∀ i, ⟪d.φ i,x⟫ ≠ 0 → d.φ i ∈ U) :
    ∀ y ∈ U, ∃ x ∈ U, d.op x = y := by
  let T : U →ₗ[ℝ] U := d.op.toLinearMap.restrict (fun x hx => d.maps hx (h x hx))
  have hi : Function.Injective T := fun x y he =>
    Subtype.ext (d.injective (congrArg Subtype.val he : d.op x.val = d.op y.val))
  intro y hy
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi ⟨y,hy⟩
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

end Damping

omit [CompleteSpace H] in
theorem factor {D : H →L[ℝ] H} {T S : H →L[ℝ] L} (A : H →L[ℝ] L) (t ω : ℝ)
    (ht : T.comp D = T) (hs : S.comp D = S) :
    blend ω (blend t (A.comp D) T) S = (blend ω (blend t A T) S).comp D := by
  unfold blend
  rw [add_comp,smul_comp,smul_comp,add_comp,smul_comp,smul_comp,ht,hs]

end AHT.Common.Geometry
