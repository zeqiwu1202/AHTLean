import AHT.LowerBound.Regional
import AHT.LowerBound.ThresholdProblem

/-! Derive the threshold traces for both good events from the same
local extension, using the shifted coefficient fractions. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump Threshold

variable {d m J : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} {Q : Rectangle μ U} {B τ cD δ₀ : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] X → ℝ}
    {K : Classes (Candidates X B)} {I : Interior H K A}
    {size : (Point m → ℝ) → ℝ} {L : LocalExtension I size}
    {T : Tiling U J} {r : Scales} {G : Grid d J}
    {regular : ProbabilityMeasure (Model.Obs d X) → Prop}

namespace Baseline
variable {N : ℕ} {W : Threshold.Pair N}
    (hΔ : r.Δ = W.Δ/4) (hc : cD ∈ Set.Ioc (0:ℝ) 1)
    (hC : 5 * r.δ / Q.V ≤ (H.model T G r).C)
    (hB : ∀ x, H.h.val x + 2 * (r.δ * Q.height T) ≤ B)

def fractions (r : Scales) (W : Threshold.Pair N) (cD : ℝ) (i : Bool)
    (θ : Fin J → ℝ) (j : Fin J) := fraction W cD i θ j * r.δ

theorem fractions_bound {i : Bool} {θ : Fin J → ℝ} (hD : cD ∈ Set.Ioc (0:ℝ) 1)
    (hg : W.Good cD i θ) (j : Fin J) : fractions r W cD i θ j ∈ Set.Icc (0:ℝ) (2*r.δ) := by
  obtain ⟨hl,hu⟩ := fraction_bounds hD.1 hD.2 hg j
  exact ⟨mul_nonneg hl r.amplitude.1.le,mul_le_mul_of_nonneg_right hu r.amplitude.1.le⟩

theorem threshold_trace {i : Bool} {θ : Fin J → ℝ} {φ : Candidates X B}
    (hφ : Regional H (Q.combination T (fractions r W cD i θ)
      ((H.setting T G r W hΔ hc hC hB).adjust i θ)) (Threshold.shift i * (r.δ*r.Δ)) φ) :
    (H.setting T G r W hΔ hc hC hB).Trace (H.auxiliary T G r) i θ φ := by
  let F := H.setting T G r W hΔ hc hC hB
  constructor
  intro x hx
  change φ.val x - H.h.val x =
    (∑ j, fraction W cD i θ j * (r.δ * Q.localBump T j x)) + F.adjust i θ * Q.auxBump T x +
      Threshold.shift i * Q.geo.indicator (fun y => r.δ*r.Δ*H.v y) x
  by_cases hg : x ∈ Q.geo
  · have hr : x ∉ Q.region := fun h => Set.disjoint_left.mp Q.apart h hg
    rw [hφ.geo_eq x hg,Set.indicator_of_mem hg]
    simp only [Rectangle.localBump,Rectangle.auxBump,Set.indicator_of_notMem hr,
      mul_zero,Finset.sum_const_zero,zero_add,mul_assoc]
  have hr : x ∈ Q.region := by
    rcases hx with (hh|hh) | hh
    · exact hh.1
    · exact False.elim (hg hh)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
    exact hj.1
  rw [hφ.local_eq x hr,Q.combination_eq T _ _ hr,Set.indicator_of_notMem hg,mul_zero,add_zero]
  simp only [fractions,mul_assoc,F]

end Baseline

namespace LocalBudget
variable (D : LocalBudget L T r) (G : Grid d J) [IsProbabilityMeasure μ]

include D in
theorem threshold {N : ℕ} (W : Threshold.Pair N) (hΔ : r.Δ = W.Δ/4)
    (hc : cD ∈ Set.Ioc (0:ℝ) 1)
    (hC : 5 * r.δ / Q.V ≤ (H.model T G r).C)
    (hB : ∀ x, H.h.val x + 2 * (r.δ * Q.height T) ≤ B)
    (M : Geometry H K cD δ₀) (ht : r.δ ≤ δ₀)
    (hr : ∀ θ, Box θ → regular ⟨(H.setting T G r W hΔ hc hC hB).law θ,inferInstance⟩) :
    Nonempty (Threshold.Choices (H.setting T G r W hΔ hc hC hB) K regular) := by
  let F := H.setting T G r W hΔ hc hC hB
  refine ⟨H.auxiliary T G r,?_,?_,?_,fun _ θ hb _ => hr θ hb⟩
  · intro θ _ hg
    obtain ⟨φ,hφ,he⟩ := D.null (Baseline.fractions_bound hc hg) (F.adjust_bounds hg)
    refine ⟨φ,hφ,Baseline.threshold_trace hΔ hc hC hB ?_⟩
    rw [show Threshold.shift false = 0 from rfl,zero_mul]
    exact he
  · intro θ _ hg
    obtain ⟨φ,hφ,he⟩ := D.alt (Baseline.fractions_bound hc hg) (F.adjust_bounds hg)
    refine ⟨φ,hφ,Baseline.threshold_trace hΔ hc hC hB ?_⟩
    rw [show Threshold.shift true = 1 from rfl,one_mul]
    exact he
  intro φ hφ
  have h := M.lower _ r.pos (r.le.trans ht) φ hφ
  have he : cD * (r.δ*r.Δ) = cD * (F.δ*W.Δ/4) := by
    change cD * (r.δ*r.Δ) = cD * (r.δ*W.Δ/4)
    rw [hΔ]
    ring
  rw [he] at h
  exact h

end LocalBudget
end AHT.LowerBound
