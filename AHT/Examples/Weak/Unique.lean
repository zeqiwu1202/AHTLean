import AHT.Examples.Weak
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The test-function definition implies local_integrable integrability and
uniqueness of the weak derivative on any open domain. -/
open MeasureTheory Real Filter Set
open scoped ContDiff Topology
noncomputable section
namespace AHT.Examples.Weak
open Slutsky

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} {D : Set Y}
  {f a b : Y → ℝ} {u : Y}

theorem local_integrable (h : Weak ν D u f a) (hD : IsOpen D) : LocallyIntegrableOn a D ν := by
  intro x hx
  obtain ⟨ψ,hs,hc,hd,_,he⟩ := exists_contDiff_tsupport_subset (n := 1) (hD.mem_nhds hx)
  let V := D ∩ {y | 1/2 < ψ y}
  have ho : IsOpen V := hD.inter (isOpen_lt continuous_const hd.continuous)
  have hxV : x ∈ V := ⟨hx,by simp [he]; norm_num⟩
  refine ⟨V,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxV),?_⟩
  have hi : Integrable (fun y => ψ y * a y) (ν.restrict V) :=
    (h ψ hd hc hs).1.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hm : Measurable (fun y => (ψ y)⁻¹) := hd.continuous.measurable.inv
  have hb : ∀ᵐ y ∂ν.restrict V, ‖(ψ y)⁻¹‖ ≤ 2 := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    have ht : 1/2 < ψ y := hy.2
    have hp : 0 < ψ y := by linarith
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),← one_div,div_le_iff₀ hp]
    linarith
  apply (hi.bdd_mul hm.aestronglyMeasurable hb).congr
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  have ht : 1/2 < ψ y := hy.2
  exact inv_mul_cancel_left₀ (by linarith) _

theorem unique (hD : IsOpen D) (ha : Weak ν D u f a) (hb : Weak ν D u f b) :
    a =ᵐ[ν.restrict D] b := by
  have he : ∀ᵐ x ∂ν, x ∈ D → (a-b) x = 0 := by
    apply hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((local_integrable ha hD).sub (local_integrable hb hD))
    intro ψ hψ hc hs
    have hd : ContDiff ℝ 1 ψ :=
      hψ.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
    obtain ⟨hi,_,h₁⟩ := ha ψ hd hc hs
    obtain ⟨hj,_,h₂⟩ := hb ψ hd hc hs
    simp only [smul_eq_mul]
    rw [← full hs]
    simp_rw [Pi.sub_apply,mul_sub]
    rw [integral_sub hi hj,h₁,h₂,sub_self]
  change ∀ᵐ x ∂ν.restrict D, a x = b x
  rw [ae_restrict_iff' hD.measurableSet]
  exact he.mono fun _ hx h => sub_eq_zero.mp (hx h)

end AHT.Examples.Weak
