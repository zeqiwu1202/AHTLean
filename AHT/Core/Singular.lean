import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Smallest singular value, defined variationally in Euclidean space.
For a full row rank rectangular matrix apply minStretch to its transpose. -/
open ContinuousLinearMap Metric Real
noncomputable section
namespace AHT
namespace Spectral
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

def minStretch (A : E →L[ℝ] F) := sInf ((fun x => ‖A x‖) '' sphere (0:E) 1)

theorem minStretch_nonneg (A : E →L[ℝ] F) : 0 ≤ minStretch A :=
  Real.sInf_nonneg (by rintro _ ⟨x,_,rfl⟩; exact norm_nonneg _)

theorem minStretch_unit (A : E →L[ℝ] F) {x : E} (hx : ‖x‖ = 1) :
    minStretch A ≤ ‖A x‖ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨z,_,rfl⟩; exact norm_nonneg _⟩
  · exact ⟨x, by simpa [mem_sphere] using hx, rfl⟩

theorem minStretch_le (A : E →L[ℝ] F) (x : E) : minStretch A * ‖x‖ ≤ ‖A x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have hx := norm_pos_iff.mpr hz
  have h := minStretch_unit A (x := ‖x‖⁻¹ • x) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne'])
  rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hx.le, inv_mul_eq_div] at h
  exact (le_div_iff₀ hx).mp h

theorem injective_of_pos (A : E →L[ℝ] F) (ha : 0 < minStretch A) : Function.Injective A := by
  intro x y h
  have hu := minStretch_le A (x-y)
  rw [map_sub, h, sub_self, norm_zero] at hu
  by_contra hz
  exact (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).not_ge hu

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem minStretch_attained (A : E →L[ℝ] F) :
    ∃ x, ‖x‖ = 1 ∧ minStretch A = ‖A x‖ := by
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) A.continuous.norm.continuousOn
  have hx' : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  refine ⟨x,hx',le_antisymm (minStretch_unit A hx') ?_⟩
  unfold minStretch
  refine le_csInf ⟨_,x,hx,rfl⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  exact hmin hz

theorem minStretch_pos (A : E →L[ℝ] F) (ha : Function.Injective A) :
    0 < minStretch A := by
  obtain ⟨x,hx,h⟩ := minStretch_attained A
  rw [h, norm_pos_iff]
  intro hz
  have he : x = 0 := ha (by rw [hz, map_zero])
  simp [he] at hx

theorem minStretch_perturb (A B : E →L[ℝ] F) :
    minStretch A ≤ minStretch B + ‖A-B‖ := by
  obtain ⟨x,hx,h⟩ := minStretch_attained B
  have hu := (A-B).le_opNorm x
  rw [sub_apply, hx, mul_one] at hu
  have ht := norm_add_le (A x - B x) (B x)
  rw [sub_add_cancel] at ht
  linarith [minStretch_unit A hx]

/-- Stewart–Sun perturbation inequality at the smallest singular value. -/
theorem minStretch_weyl (A B : E →L[ℝ] F) :
    |minStretch A - minStretch B| ≤ ‖A-B‖ := by
  have hh := minStretch_perturb B A
  rw [norm_sub_rev] at hh
  exact abs_le.mpr ⟨by linarith,by linarith [minStretch_perturb A B]⟩

theorem le_adjoint_minStretch (A : E →L[ℝ] E) : minStretch A ≤ minStretch (adjoint A) := by
  by_cases ha : 0 < minStretch A
  · have hinj : Function.Injective A.toLinearMap := injective_of_pos A ha
    have hs : Function.Surjective A := LinearMap.surjective_of_injective hinj
    obtain ⟨y,hy,he⟩ := minStretch_attained (adjoint A)
    obtain ⟨x,hx⟩ := hs y
    have h₁ := minStretch_le A x
    rw [hx,hy] at h₁
    have h₂ := (le_abs_self _).trans (abs_real_inner_le_norm (adjoint A y) x)
    rw [adjoint_inner_left, hx, real_inner_self_eq_norm_sq, hy, one_pow, ← he] at h₂
    calc
      minStretch A ≤ minStretch A * (minStretch (adjoint A) * ‖x‖) :=
        le_mul_of_one_le_right ha.le h₂
      _ = minStretch (adjoint A) * (minStretch A * ‖x‖) := by ring
      _ ≤ minStretch (adjoint A) := mul_le_of_le_one_right (minStretch_nonneg _) h₁
  exact (le_of_not_gt ha).trans (minStretch_nonneg _)

theorem minStretch_adjoint (A : E →L[ℝ] E) : minStretch (adjoint A) = minStretch A := by
  apply le_antisymm _ (le_adjoint_minStretch A)
  simpa only [adjoint_adjoint] using le_adjoint_minStretch (adjoint A)

end Spectral
end AHT
