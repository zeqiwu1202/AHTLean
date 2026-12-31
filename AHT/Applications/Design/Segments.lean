import AHT.Applications.Design.Coordinates
import AHT.Applications.Design.Monardo

/-! At zero dependence the two segment specifications agree pointwise
with ordinary logit, independently of segment membership. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Logit
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → I → ℝ}

variable {G : Type} [Fintype G] [DecidableEq G]

def denominator (g : I → G) (v : I → ℝ) (r : ℝ) (a : G) :=
  ∑ i with g i = a, exp (v i / (1-r))

def nested (g : I → G) (v : I → ℝ) (r : ℝ) (i : I) :=
  exp (v i / (1-r)) * (denominator g v r (g i)) ^ (-r) /
    (1 + ∑ a, (denominator g v r a) ^ (1-r))

def normal (g : I → G) (v : I → ℝ) (r : ℝ) (z : G → ℝ) (outside : ℝ) (i : I) :=
  exp ((v i + z (g i)) / (1-r)) /
    (exp (outside / (1-r)) + ∑ j, exp ((v j + z (g j)) / (1-r)))

theorem nested_zero (g : I → G) (v : I → ℝ) : nested g v 0 = share v := by
  funext i
  simp only [nested,denominator,sub_zero,neg_zero,rpow_zero,rpow_one,mul_one,div_one,
    Finset.sum_fiberwise,share,scale]

omit [Fintype G] [DecidableEq G] in
theorem normal_zero (g : I → G) (v : I → ℝ) : normal g v 0 0 0 = share v := by
  funext i
  simp [normal,share,scale]

theorem zero_market (g : I → G) (x : I → ℝ) (F : Ω → I → ℝ) (μ : Measure Ω) :
    (fun i => ∫ z, nested g (x+F z) 0 i ∂μ) = market μ F x ∧
    (fun i => ∫ z, normal g (x+F z) 0 0 0 i ∂μ) = market μ F x := by
  simp only [nested_zero,normal_zero,and_self]
  rfl

variable {X : Type} (D : Market.Inverse X)

theorem demand_symmetry {i : I} (σ : Equiv.Perm I) (hi : σ i = i)
    (T : X → X) (F : X → Ω → I → ℝ) (hF : ∀ x, Measurable (F x))
    (hσ : ∀ x z, F (T x) z = F x z ∘ σ)
    (s ξ : X → ℝ → I → ℝ) (hs : ∀ x y, s (T x) y = s x y ∘ σ)
    (hm : ∀ x y, market μ (F x) (ξ x y) = s x y)
    (hd : ∀ x y, D.first x y = ξ x y i) (x : X) :
    D.target (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp) (T x) =
      D.target (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp) x := by
  refine Market.symmetric D ?_ x
  intro z y
  have he : ξ (T z) y = ξ z y ∘ σ := by
    apply relabel_inverse (μ := μ) (hF z)
    rw [← show F (T z) = fun a => F z a ∘ σ from funext (hσ z),hm,hm,hs]
  rw [hd,hd,he,Function.comp_apply,hi]

end Logit
end AHT.Applications.Design
