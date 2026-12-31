import AHT.Applications.Design.Quality
import AHT.Applications.Design.Crossing

/-! Monardo design. Hold W fixed and use its independent pair of
qualities. The conditional equations only require correct recovery
almost everywhere on the realized support. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Market

variable {X : Type} (D : Inverse X) (x : ℝ × ℝ → X) (y : ℝ × ℝ → ℝ)
    {r s : ℝ}

def Recovery :=
  ∀ᵐ z ∂quality.prod quality,
    D.first (x z) (y z) = z.1 ∧ D.second (x z) (y z) = z.2

theorem median (h : Recovery D x y) (hr : r ∈ Ico (0:ℝ) 1) :
    (∫ z, hit (y z) (D.target hr (x z)) ∂quality.prod quality) = 1/2 := by
  have he : (fun z => hit (y z) (D.target hr (x z))) =ᵐ[quality.prod quality]
      (Function.uncurry fun a b => hit a (r*b)) := by
    filter_upwards [h] with z hz
    simp only [Function.uncurry,hit,D.threshold,hz.1,hz.2]
  have hr' (f : ℝ → ℝ) : (∫ b, f (-(r*b)) ∂quality) = ∫ b, f (r*b) ∂quality := by
    simpa only [mul_neg] using quality_symm (fun b => f (r*b))
  rw [integral_congr_ae he,integral_prod _ (hit_integrable _ _ (by fun_prop))]
  simpa only [probReal_univ] using
    hit_half quality_symm (g := fun b => r*b) (by fun_prop) hr'

theorem separated (h : Recovery D x y) (hr : r ∈ Ico (0:ℝ) 1) (hs : s ∈ Ico (0:ℝ) 1)
    (hrs : r < s) :
    0 < (quality.prod quality) {z | D.target hr (x z) < y z ∧ y z < D.target hs (x z)} := by
  refine (wedge hr hs hrs).trans_le (measure_mono_ae ?_)
  filter_upwards [h] with z hz
  rintro ⟨ha,hb⟩
  exact D.two_targets hr hs _ _ (by rw [hz.1,hz.2]; exact ha) (by rw [hz.1,hz.2]; exact hb)

theorem continuum (h : Recovery D x y) :
    Function.Injective (fun r : Ico (0:ℝ) 1 => D.target r.property) := by
  have hne {r s : Ico (0:ℝ) 1} (hrs : r < s) : D.target r.property ≠ D.target s.property := by
    intro he
    have hp := separated D x y h r.property s.property hrs
    have hu : {z | D.target r.property (x z) < y z ∧ y z < D.target s.property (x z)} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun z hz => (show _ < _ from hz.1).not_ge
        (by rw [he]; exact hz.2.le)
    rw [hu,measure_empty] at hp
    exact lt_irrefl _ hp
  intro r s he
  exact le_antisymm (le_of_not_gt fun hs => hne hs he.symm) (le_of_not_gt fun hr => hne hr he)

theorem symmetric {σ : X → X} (h : ∀ x y, D.first (σ x) y = D.first x y) (x : X) :
    D.target (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp) (σ x) =
      D.target (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp) x := by
  have h0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := by simp
  apply (D.strict x h0).injective
  rw [D.target_eq]
  simpa only [Inverse.gap,h,zero_mul,sub_zero] using D.target_eq h0 (σ x)

end Market
end AHT.Applications.Design
