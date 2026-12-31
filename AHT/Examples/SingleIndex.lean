import AHT.Examples.Transport
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A translated ball in the kernel of each arbitrary single index -/

open MeasureTheory Metric Module
noncomputable section
namespace AHT.Examples.SingleIndex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem unit_kernel (d : 2 ≤ finrank ℝ V) (β : V →ₗ[ℝ] ℝ) :
    ∃ u, β u = 0 ∧ ‖u‖ = 1 := by
  have h := β.finrank_range_add_finrank_ker
  have hu := (LinearMap.range β).finrank_le
  rw [Module.finrank_self] at hu
  haveI : Nontrivial (LinearMap.ker β) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : LinearMap.ker β)
  have hn : ‖v.val‖ ≠ 0 := norm_ne_zero_iff.mpr fun hz => hv (Subtype.ext hz)
  refine ⟨‖v.val‖⁻¹ • v.val, ?_, ?_⟩
  · rw [map_smul, LinearMap.mem_ker.mp v.property, smul_zero]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

omit [FiniteDimensional ℝ V] in
theorem translate {r : ℝ} (hr : 0 < r) {u : V} (hu : ‖u‖ = 1) (c : V) :
    (fun x => x + (3*r) • u) '' ball c r ⊆ ball c (4*r) ∧
      Disjoint (ball c r) ((fun x => x + (3*r) • u) '' ball c r) := by
  have h (x : V) (hx : x ∈ ball c r) :
      r < dist (x + (3*r) • u) c ∧ dist (x + (3*r) • u) c < 4*r := by
    rw [mem_ball, dist_eq_norm] at hx
    rw [dist_eq_norm, show x + (3*r) • u - c = (3*r) • u + (x - c) by abel]
    have he : ‖(3*r) • u‖ = 3*r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu,mul_one]
    have hl := norm_sub_le ((3*r) • u + (x-c)) (x-c)
    rw [add_sub_cancel_right] at hl
    constructor <;> linarith [norm_add_le ((3*r) • u) (x-c)]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).2
  · apply Set.disjoint_left.mpr
    rintro _ hy ⟨x,hx,rfl⟩
    exact (h x hx).1.not_ge (mem_ball.mp hy).le

theorem separation [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddRightInvariant]
    (d : 2 ≤ finrank ℝ V) (β : V →ₗ[ℝ] ℝ) (g : ℝ → ℝ)
    {D : Set V} {c : V} {r : ℝ} (hr : 0 < r) (hD : ball c (4*r) ⊆ D)
    {v : V → ℝ} (hz : ∀ x ∉ ball c r, v x = 0)
    (hn : (∫ x in ball c r, |v x| ∂μ) = 1) (hv : IntegrableOn v (ball c r) μ)
    {δ : ℝ} (hp : 0 < δ) (hi : IntegrableOn (fun x => |g (β x) - δ * v x|) D μ) :
    δ ≤ ∫ x in D, |g (β x) - δ * v x| ∂μ := by
  obtain ⟨u,hu,hv'⟩ := unit_kernel d β
  obtain ⟨hsub,hd⟩ := translate hr hv' c
  refine separated_image (φ := fun x => g (β x)) measurableSet_ball
    ((ball_subset_ball (by linarith : r ≤ 4*r)).trans hD) (hsub.trans hD) hd
    (measurePreserving_add_right μ _) (Homeomorph.addRight _).measurableEmbedding
    ?_ hz hn hv hp hi
  intro x _
  simp only [map_add,map_smul,hu,smul_zero,add_zero]

end AHT.Examples.SingleIndex
