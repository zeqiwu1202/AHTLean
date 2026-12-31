import AHT.LowerBound.StructuralSobolev
import AHT.LowerBound.InstrumentSobolev
import AHT.LowerBound.Minimax

/-! Supply both deterministic regularity estimates at all resolutions.
The only instrument-space property used is the definition by restriction. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {r : ℕ} {W : Set (Point d)}

structure InstrumentDomain (W : Set (Point d)) (A : E →ₗ[ℝ] Point d → ℝ)
    (w : ℝ) : Prop where
  dimension : 0 < d
  positive : 0 < volume.real W
  measurable : MeasurableSet W
  bounded : Bornology.IsBounded W
  inside : (interior W).Nonempty
  restriction : Restriction W A (d*w)

theorem sobolev_controls (Q : Rectangle μ U) (P : InstrumentDomain W A w)
    (hm : 0 < m) (hi : (interior U).Nonempty) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hr : (r:ℝ) ≤ m*s) :
    ∃ D : Domains U (volume.restrict W), Nonempty
      (Smoothness D Q A (localSize (m*s) r) s w) := by
  obtain ⟨X₀⟩ := window_exists hm hi
  obtain ⟨W₀⟩ := window_exists P.dimension P.inside
  let D : Domains U (volume.restrict W) :=
    ⟨X₀,W,W₀,P.positive,Measure.AbsolutelyContinuous.rfl⟩
  obtain ⟨C₀,h₀⟩ := P.restriction.one P.measurable P.bounded
  let S := max (max 0 C₀) (max (W₀.evenConstant w) (max (W₀.oddConstant w) (W₀.auxConstant w)))
  have h₁ : 0 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C₀ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : W₀.evenConstant w ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : W₀.oddConstant w ≤ S :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₅ : W₀.auxConstant w ≤ S :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨D,S,Q.sizeConstant (D.tiling 1 1) s r,?_,?_⟩
  · intro b x
    let T := W₀.dyadic m (Nat.mul_comm d m).symm x b
    exact T.localProfiles P.positive P.measurable P.restriction hw h₁
      (fun ρ hρ => (h₀ ρ hρ).mono h₂) h₃ h₄ h₅
  exact fun b x => Q.size_control (D.tiling b x) hs hr

end AHT.LowerBound
