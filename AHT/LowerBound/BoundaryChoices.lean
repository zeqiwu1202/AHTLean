import AHT.LowerBound.Regional

/-! Construction of the null and alternative structural functions
for the positive and extrapolated boundary priors. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d m J : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} {Q : Rectangle μ U} {B τ cD δ₀ : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] X → ℝ}
    {K : Classes (Candidates X B)} {I : Interior H K A}
    {size : (Point m → ℝ) → ℝ} {L : LocalExtension I size}
    {T : Tiling U J} {r : Scales} {G : Grid d J}
    {regular : ProbabilityMeasure (Model.Obs d X) → Prop}

namespace BoundaryBudget
variable (D : BoundaryBudget L T r) (G : Grid d J)
variable (hΔ : r.Δ ≤ 1/4)
include D hΔ

theorem null_boundary (θ : Fin J → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc (0:ℝ) 1) :
    ∃ φ ∈ K.restricted, (H.family T G r 3).Trace θ 0 φ.val := by
  have hu : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hb (j) : -(0:ℝ)*r.Δ ≤ θ j ∧ θ j ≤ 1 := by simpa using hθ j
  obtain ⟨ha,hb'⟩ := Baseline.boundary_coefficients H T G hu hb hΔ
  have h := D.small _ ((H.family T G r 3).adjust θ _) ha ⟨by linarith [hb'.1,r.amplitude.1],hb'.2⟩
  obtain ⟨φ,hφ,he⟩ := L.null T (fun j => (ha j).1)
    (by linarith [hb'.1,r.amplitude.1]) h.1
  exact ⟨φ,hφ,Baseline.trace hu hb (by rw [zero_mul]; exact he)⟩

theorem alternative_boundary (θ : Fin J → ℝ) (hθ : ∀ j, θ j ∈ (H.family T G r 3).box) :
    ∃ φ ∈ K.full, (H.family T G r 3).Trace θ 1 φ.val := by
  have hu : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hb (j) : -(1:ℝ)*r.Δ ≤ θ j ∧ θ j ≤ 1 := by
    have hh : θ j ∈ Set.Icc (-r.Δ) 1 := hθ j
    simpa only [neg_mul,one_mul] using hh
  obtain ⟨ha,hb'⟩ := Baseline.boundary_coefficients H T G hu hb hΔ
  have h := D.small _ ((H.family T G r 3).adjust θ _) ha ⟨by linarith [hb'.1,r.amplitude.1],hb'.2⟩
  obtain ⟨φ,hφ,he⟩ := L.alternative T (fun j => (ha j).1)
    (by linarith [hb'.1,r.amplitude.1]) r.pos.le h.1 h.2
  exact ⟨φ,hφ,Baseline.trace hu hb (by rw [one_mul]; exact he)⟩

variable [IsProbabilityMeasure μ]

theorem boundary (W : Geometry H K cD δ₀) (ht : r.δ ≤ δ₀)
    (hr : ∀ φ, regular ⟨(H.model T G r).obsLaw φ,inferInstance⟩) :
    Nonempty ((H.family T G r 3).Choices K regular cD) := by
  classical
  haveI : Nonempty (Candidates X B) := ⟨H.h⟩
  choose! u hu he using D.null_boundary G hΔ
  choose! v hv hf using D.alternative_boundary G hΔ
  refine ⟨u,v,he,hf,hu,hv,fun θ _ => hr (v θ),W.positive.le,?_⟩
  intro φ hφ
  have h := W.lower _ r.pos (r.le.trans ht) φ hφ
  rw [show cD * (r.δ*r.Δ) = cD * r.Δ * r.δ by ring] at h
  exact h

end BoundaryBudget
namespace LocalBudget
variable (D : LocalBudget L T r) (G : Grid d J)
include D

theorem null_boundary (θ : Fin J → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc (0:ℝ) 1) :
    ∃ φ ∈ K.restricted, (H.family T G r 3).Trace θ 0 φ.val := by
  have hu : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hb (j) : -(0:ℝ)*r.Δ ≤ θ j ∧ θ j ≤ 1 := by simpa using hθ j
  have hw (j) : θ j ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [(hθ j).1],(hθ j).2⟩
  obtain ⟨φ,hφ,he⟩ := D.null (Baseline.weights_bounds hu hb)
    ((H.family T G r 3).adjustment rfl hu hw)
  exact ⟨φ,hφ,Baseline.trace hu hb (by rw [zero_mul]; exact he)⟩

theorem alternative_boundary (θ : Fin J → ℝ) (hθ : ∀ j, θ j ∈ (H.family T G r 3).box) :
    ∃ φ ∈ K.full, (H.family T G r 3).Trace θ 1 φ.val := by
  have hu : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hb (j) : -(1:ℝ)*r.Δ ≤ θ j ∧ θ j ≤ 1 := by
    have hh : θ j ∈ Set.Icc (-r.Δ) 1 := hθ j
    simpa only [neg_mul,one_mul] using hh
  have hw (j) := (H.family T G r 3).box_subset (hθ j)
  obtain ⟨φ,hφ,he⟩ := D.alt (Baseline.weights_bounds hu hb)
    ((H.family T G r 3).adjustment rfl hu hw)
  exact ⟨φ,hφ,Baseline.trace hu hb (by rw [one_mul]; exact he)⟩

variable [IsProbabilityMeasure μ]

theorem boundary (W : Geometry H K cD δ₀) (ht : r.δ ≤ δ₀)
    (hr : ∀ φ, regular ⟨(H.model T G r).obsLaw φ,inferInstance⟩) :
    Nonempty ((H.family T G r 3).Choices K regular cD) := by
  classical
  haveI : Nonempty (Candidates X B) := ⟨H.h⟩
  choose! u hu he using D.null_boundary G
  choose! v hv hf using D.alternative_boundary G
  refine ⟨u,v,he,hf,hu,hv,fun θ _ => hr (v θ),W.positive.le,?_⟩
  intro φ hφ
  have h := W.lower _ r.pos (r.le.trans ht) φ hφ
  rw [show cD * (r.δ*r.Δ) = cD * r.Δ * r.δ by ring] at h
  exact h

end LocalBudget
end AHT.LowerBound
