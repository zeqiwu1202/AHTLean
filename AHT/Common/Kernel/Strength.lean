import AHT.Common.Kernel.Localized
import AHT.Common.Kernel.Markov

/-! A single choice of the averaging coefficient works before selecting
the initial shell, the transport, or the exponent. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open Spline
variable {κ h w : ℕ} [NeZero κ] [NeZero d] (g : Detail κ h) (o : BRS.Order κ d)

theorem fixed_strength (hu : 0 < u) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ b : ℕ, ∀ v : ℝ, ∀ hv : 0 ≤ v,
      OnRings ((Detail.contrasts (stages h hu b) g o).damp hv) u b θ := by
  obtain ⟨M,hM,hb⟩ := bounded g
  let θ := (M^d)⁻¹
  have hp : 0 < θ := by unfold θ; positivity
  refine ⟨θ,hp,fun b v hv => ?_⟩
  let z := Detail.contrasts (stages h hu b) g o
  have he (i : ℕ) : ⇑((z.damp hv).φ i) =ᵐ[uniformCube d] g.multi d (u*(b+i)) := by
    have hs : (stages h hu b).depth i = u*(b+i) := by
      simp [stages,BRS.Levels.depth,Nat.mul_add,Nat.mul_comm]
    rw [← hs]
    exact embed_ae isCompact_Icc _
  refine ⟨hu,hp,?_,fun i => (integral_congr_ae (he i)).trans (g.multi_mean _ _),?_⟩
  · intro i
    filter_upwards [he i] with x hx ht
    rw [hx]
    exact not_not.mp fun hn => ht (located g hu hn)
  · intro i
    filter_upwards [he i] with x hx
    rw [hx,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (magnitude g d u (b+i) hb x) hp.le).trans_eq
      (inv_mul_cancel₀ (pow_pos hM d).ne')

theorem choose_transition (hu : 0 < u) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ F : Iso (uniformCube d) (uniformCube w),
      ∀ b : ℕ, ∀ v : ℝ, ∀ hv : 0 ≤ v,
      Nonempty (Realization ((transport F u c).comp
        ((Detail.contrasts (stages h hu b) g o).damp hv).op)) := by
  obtain ⟨θ,hp,hθ⟩ := fixed_strength g o hu
  let c := θ/(1+θ)
  have hc : c ∈ Ioo (0:ℝ) 1 := ⟨by unfold c; positivity,
    (div_lt_one (by positivity)).mpr (by linarith)⟩
  have he : (1-c)*θ = c := by
    unfold c
    field_simp
    ring
  exact ⟨c,hc,fun F b v hv => ⟨realization F (hθ b v hv) hc he⟩⟩

end AHT.Common.Kernel
