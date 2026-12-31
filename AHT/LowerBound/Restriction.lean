import AHT.LowerBound.SobolevScaling
import AHT.LowerBound.Realization

/-! The restriction norm on a bounded instrument domain. Any smooth
compactly supported extension provides an upper bound on that norm. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound
open Bump

variable {d J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Point d)} {p : ℝ} {A : E →ₗ[ℝ] Point d → ℝ}

/-- The usual elementary consequence of defining the norm by an infimum over
extensions. The space may fix representatives arbitrarily outside W. -/
def Restriction (W : Set (Point d)) (A : E →ₗ[ℝ] Point d → ℝ) (p : ℝ) :=
  ∀ g : Point d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ e : E, ‖e‖ ≤ fourierNorm p g ∧ Measurable (A e) ∧ Set.EqOn (A e) g W

def cutoff (d : ℕ) (R : ℝ) (x : Point d) :=
  ∏ i, Real.smoothTransition (R+1 - x i) * Real.smoothTransition (R+1 + x i)

theorem cutoff_smooth (d : ℕ) (R : ℝ) : ContDiff ℝ ∞ (cutoff d R) :=
  contDiff_prod (f := fun (i : Fin d) (x : Point d) =>
    Real.smoothTransition (R+1 - x i) * Real.smoothTransition (R+1 + x i))
    fun i _ => (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_apply ℝ ℝ i))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_apply ℝ ℝ i)))

theorem cutoff_compact (d : ℕ) (R : ℝ) : HasCompactSupport (cutoff d R) := by
  apply HasCompactSupport.intro
    (isCompact_Icc (a := fun _ : Fin d => -R-1) (b := fun _ => R+1))
  intro x hx
  by_contra h
  apply hx
  constructor
  · intro i
    by_contra! hn
    exact h (prod_eq_zero (mem_univ i) (by rw [Real.smoothTransition.zero_of_nonpos
      (by linarith : R+1+x i ≤ 0),mul_zero]))
  intro i
  by_contra! hn
  exact h (prod_eq_zero (mem_univ i) (by rw [Real.smoothTransition.zero_of_nonpos
    (by linarith : R+1-x i ≤ 0),zero_mul]))

theorem cutoff_one {x : Point d} {R : ℝ} (hx : ‖x‖ ≤ R) : cutoff d R x = 1 := by
  apply prod_eq_one
  intro i _
  have h := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs,abs_le] at h
  rw [Real.smoothTransition.one_of_one_le (by linarith [h.2] : 1 ≤ R+1-x i),
    Real.smoothTransition.one_of_one_le (by linarith [h.1] : 1 ≤ R+1+x i),one_mul]

namespace Restriction
variable (Y : Restriction W A p) (hW : MeasurableSet W)
include Y hW

theorem represented {ρ : Measure (Point d)} (hρ : ρ ≪ volume.restrict W)
    {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Represented A ρ g (fourierNorm p g) := by
  obtain ⟨e,he,hm,hu⟩ := Y g hg hc
  refine ⟨e,he,hm,hρ.ae_eq ?_⟩
  filter_upwards [ae_restrict_mem hW] with x hx
  exact hu hx

theorem one (h : Bornology.IsBounded W) :
    ∃ C, ∀ ρ : Measure (Point d), ρ ≪ volume.restrict W →
      Represented A ρ (fun _ => 1) C := by
  obtain ⟨R,hR⟩ := h.exists_norm_le
  refine ⟨fourierNorm p (cutoff d R),fun ρ hρ => ?_⟩
  obtain ⟨e,he,hm,hu⟩ := Y _ (cutoff_smooth d R) (cutoff_compact d R)
  refine ⟨e,he,hm,hρ.ae_eq ?_⟩
  filter_upwards [ae_restrict_mem hW] with x hx
  exact (hu hx).trans (cutoff_one (hR x hx))

end Restriction
end AHT.LowerBound
