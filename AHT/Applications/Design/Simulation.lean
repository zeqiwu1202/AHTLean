import AHT.Applications.Design.Mixed

/-! # Compiani simulation at the realized covariates

All nonfocal primitive draws are held fixed. The same structural function
applies for every instrument realization. The regressor pair comprises
the price vector and all log share ratios. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Logit
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → I → ℝ}

variable [DecidableEq I] (o : I) (c : ℝ) (Δ : ℝ → ℝ)

abbrev Regressors (I : Type) := (I → ℝ) × (I → ℝ)

def structureAt (x : Regressors I) := qualityIndex o x.1 c Δ (share x.2) o - 1

def own (o : I) (x : Regressors I) := x.1 o

variable (q ξ z η : I → ℝ)

def observation (u v : ℝ) : Regressors I :=
  let ε := Function.update ξ o (1-u)
  let p := fun i => 2*(z i + Function.update η o v i) + ε i
  (p, odds (mix o p c Δ (q+ε)))

theorem price_eq (u v : ℝ) : own o (observation o c Δ q ξ z η u v) = Prices.price (z o) u v := by
  simp [own,observation,Prices.price]

theorem outcome (u v : ℝ) :
    structureAt o c Δ (observation o c Δ q ξ z η u v) = q o - u := by
  simp only [structureAt,observation,log_recovery,Function.update_self,sub_sub_cancel]

theorem partial_identification :
    Function.Injective (Prices.perturbed (own o) (structureAt o c Δ)) ∧
    ∀ r : ℝ, Prices.admissible variance (q o) (observation o c Δ q ξ z η)
      (Prices.perturbed (own o) (structureAt o c Δ) r) :=
  ⟨Prices.continuum _ _ _ (price_eq o c Δ q ξ z η),
   Prices.identified _ _ _ (by unfold variance; norm_num) (price_eq o c Δ q ξ z η)
    (outcome o c Δ q ξ z η)⟩

end Logit
end AHT.Applications.Design
