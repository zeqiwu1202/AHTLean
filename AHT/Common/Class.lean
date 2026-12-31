import AHT.Common.Admissible

/-! A common class of transformed laws. The same constants are chosen for
all sample sizes and testing levels. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {B τ r ω : ℝ}
variable {C b L : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ[ℝ] Point d → ℝ} {H : Classes (Candidates X B)}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1} {ξ : Measure X} {ν : Measure (Point d)}
    {old : ProbabilityMeasure (Model.Obs d X) → Prop} {π : Measure (Point d × X)}
    [IsProbabilityMeasure π]

structure Originals (H : Classes (Candidates X B)) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (ξ : Measure X) (ν : Measure (Point d)) (A : E →ₗ[ℝ] Point d → ℝ) (C : ℝ)
    (π : Measure (Point d × X)) (old : ProbabilityMeasure (Model.Obs d X) → Prop) : Prop where
  bound : 1 ≤ C
  regular : ∀ p, old p → originalRegular H ht ξ ν A C p
  x : ∀ p, old p → π.map Prod.snd = (p : Measure (Model.Obs d X)).map (fun z => z.2.1)
  w : ∀ p, old p → π.map Prod.fst = (p : Measure (Model.Obs d X)).map Prod.fst

structure Mixing (B τ C b L ω : ℝ) where
  keep : ℝ
  R : LowerBound.Replacement B τ keep
  density : keep * (C+1) ≤ b
  radius : keep * C ≤ L
  weight : ω ∈ Set.Ioo (0:ℝ) 1

def choose (hB : 0 < B) (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hc : 1 ≤ C) (hb : 0 < b)
    (hl : 0 < L) (ho : ω ∈ Set.Ioo (0:ℝ) 1) : Mixing B τ C b L ω := by
  let ex := LowerBound.Replacement.choose hb hl hc
  exact ⟨ex.choose,⟨hB,ht,ex.choose_spec.1⟩,ex.choose_spec.2.1,ex.choose_spec.2.2,ho⟩

namespace Mixing
variable (M : Mixing B τ C b L ω)
def family (π : Measure (Point d × X)) [IsProbabilityMeasure π]
    (old : ProbabilityMeasure (Model.Obs d X) → Prop) (q : ProbabilityMeasure (Model.Obs d X)) :=
  ∃ p, old p ∧ q = Fresh.transform M.R π M.weight p

theorem valid (a : Originals H ht ξ ν A C π old) {q : ProbabilityMeasure (Model.Obs d X)}
    (hq : M.family π old q) : regular H ht ξ ν A b L q := by
  obtain ⟨p,hp,rfl⟩ := hq
  exact Fresh.regular_law M.R π M.weight (a.regular p hp) (a.x p hp) (a.w p hp)
    (zero_le_one.trans a.bound) M.density M.radius

theorem lower (a : Originals H ht ξ ν A C π old) {rate : ℕ → ℝ} {α : ℝ}
    (h : ((design d X B ht).problem H old).randomBound rate α) :
    ((design d X B ht).problem H (M.family π old)).lowerBound rate α :=
  preserve_risk M.R (Fresh.channel M.R π M.weight) H old (M.family π old)
    (fun p hp => Fresh.compatible_replacement M.R π M.weight p (a.w p hp))
    (fun p hp => ⟨p,hp,rfl⟩) h

variable {s w α : ℝ} {μX : Measure X} [IsProbabilityMeasure μX]

theorem finite (a : Originals H ht ξ ν A C π old)
    (levels : FiniteLevels μX H old τ s w) (ca : CaiLow) (hs : 0 ≤ s) (hw : 0 < w)
    (ha : α < 1) : ((design d X B ht).problem H (M.family π old)).lowerBound (lowerRate s w) α :=
  M.lower a (levels.original ht ca hs hw ha)

theorem dense (a : Originals H ht ξ ν A C π old)
    (levels : DenseLevels μX H old τ w) (hw : 0 < w) (ha : α < 1) :
    ((design d X B ht).problem H (M.family π old)).lowerBound (denseRate w) α :=
  M.lower a (levels.original ht hw ha)

end Mixing
end AHT.Common
