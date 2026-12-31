import AHT.LowerBound.Domains

/-! Uniform regularity for every dyadic model at every chosen amplitude. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.Smoothness
open Bump Resolution

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ} (S : Smoothness D Q A size s w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} {L : LocalExtension I size}

variable (H : Baseline Q B τ) (K : Classes (Candidates X B)) {b x : ℝ}
    (hs : 0 ≤ s) (ha : η ∈ Set.Ioc (0:ℝ) 1) (hb : Δ ∈ Set.Ioc (0:ℝ) 1)

abbrev rangeScales (D : Domains U ν) (b x : ℝ) (hs : 0 ≤ s) (w : ℝ)
    (ha : η ∈ Set.Ioc (0:ℝ) 1) (hb : Δ ∈ Set.Ioc (0:ℝ) 1) :=
  scales (D.tiling b x).count hs w ha hb

variable [IsProbabilityMeasure μ] (hx : μ ≪ ξ) (hu : D.envelope H S.S ≤ C)

include hx hu in
theorem regular_model (b x : ℝ) (φ : Candidates X B) :
    originalRegular K H.level ξ ν A C
      ⟨(H.model (D.tiling b x) (D.grid b x) (rangeScales D b x hs w ha hb)).obsLaw φ,
        inferInstance⟩ := by
  let r := rangeScales D b x hs w ha hb
  let P := H.model (D.tiling b x) (D.grid b x) r
  obtain ⟨hc,_,hr⟩ := (show max 1 (3*D.scale H/2) ≤ C ∧ 2*S.S ≤ C ∧
      D.scale H * (2 * D.radius H S.S) ≤ C by
    simpa only [Domains.envelope,max_le_iff] using hu)
  have hδ : P.ν * r.δ * (cells (m*d) b x:ℝ)^w ≤ 1 :=
    (smooth_product (s := s) (w := w) (cells_pos _ _ _) ha.1.le).trans
      (by linarith [ha.2])
  exact Model.regular_law (P := P) K (S.profiles b x) hx D.ac hc hr (D.k_nonneg H)
    (H.smoothness_scale _ _ r) hδ φ

include hx hu in
theorem regular_setting (b x : ℝ) {N : ℕ} {W : Threshold.Pair N}
    (r : Scales) (P : Threshold.Setting (H.model (D.tiling b x) (D.grid b x) r) W cD)
    (θ : Fin (cells (m*d) b x) → ℝ) (hθ : Threshold.Box θ) :
    originalRegular K H.level ξ ν A C ⟨P.law θ,inferInstance⟩ := by
  obtain ⟨hc,hr,_⟩ := (show max 1 (3*D.scale H/2) ≤ C ∧ 2*S.S ≤ C ∧
      D.scale H * (2 * D.radius H S.S) ≤ C by
    simpa only [Domains.envelope,max_le_iff] using hu)
  exact P.regular_law hθ K (S.profiles b x).toFixedProfiles hx D.ac hc hr

end AHT.LowerBound.Smoothness
