import AHT.Applications.Design.Coordinates
import AHT.Applications.Design.Compiani

/-! The two Gaussian components in the mixed logit simulation. On the
observed range, inversion recovers the quality index exactly. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Logit
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → I → ℝ}

variable [DecidableEq I] (o : I) (p : I → ℝ) (c : ℝ) (Δ : ℝ → ℝ)

def term (o : I) (p : I → ℝ) (c : ℝ) (Δ : ℝ → ℝ) (α : ℝ) (i : I) :=
  α * p i - if i = o then c * Δ (p o) else 0

omit [Fintype I] in
theorem measurable_term : Measurable (term o p c Δ) := by
  apply measurable_pi_lambda
  intro i
  unfold term
  exact (measurable_id.mul_const _).sub measurable_const

def variance : ℝ≥0 := (3/20)^2

def mix (x : I → ℝ) (i : I) :=
  (1/2:ℝ) * market (gaussianReal (-3/2) variance) (term o p 0 Δ) x i +
  (1/2:ℝ) * market (gaussianReal (-1) variance) (term o p c Δ) x i

theorem mix_properties (x : I → ℝ) :
    (∀ j, 0 < mix o p c Δ x j) ∧ ∑ j, mix o p c Δ x j < 1 := by
  obtain ⟨h₁,h₂⟩ := properties (gaussianReal (-3/2) variance) (measurable_term o p 0 Δ) x
  obtain ⟨h₃,h₄⟩ := properties (gaussianReal (-1) variance) (measurable_term o p c Δ) x
  unfold mix
  constructor
  · intro j
    linarith [h₁ j,h₃ j]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith

theorem mix_inverse : Function.Injective (mix o p c Δ) := by
  have le {x y : I → ℝ} (he : mix o p c Δ x = mix o p c Δ y) : y ≤ x := by
    intro i
    by_contra! hi
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => y k - x k)
      ⟨i,Finset.mem_univ i⟩
    have hm (k : I) : y k-x k ≤ y j-x j := hj k (Finset.mem_univ k)
    have h (m a : ℝ) :
        market (gaussianReal m variance) (term o p a Δ) x j <
          market (gaussianReal m variance) (term o p a Δ) y j :=
      integral_strict (integrable _ (measurable_term _ _ _ _) x j)
        (integrable _ (measurable_term _ _ _ _) y j)
        (fun t => stronger (by linarith [hm i]) hm (term o p a Δ t))
    have h' := congrFun he j
    unfold mix at h'
    linarith [h (-3/2) 0,h (-1) c]
  exact fun _ _ h => le_antisymm (le h.symm) (le h)

def qualityIndex (s : I → ℝ) :=
  Function.invFun (mix o p c Δ) s

theorem recover_index (x : I → ℝ) :
    qualityIndex o p c Δ (mix o p c Δ x) = x :=
  Function.leftInverse_invFun (mix_inverse o p c Δ) x

theorem log_recovery (q ξ : I → ℝ) :
    qualityIndex o p c Δ (share (odds (mix o p c Δ (q+ξ)))) o - 1 = q o - (1-ξ o) := by
  obtain ⟨ha,hb⟩ := mix_properties o p c Δ (q+ξ)
  rw [recover ha hb,recover_index,Pi.add_apply]
  ring

end Logit
end AHT.Applications.Design
