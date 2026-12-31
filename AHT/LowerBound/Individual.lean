import AHT.LowerBound.PrescribedBounds

/-! Preserve each of the three randomized risks under the replacement
step, prior to taking their maximum or restricting to binary tests. -/
noncomputable section
open Filter MeasureTheory
namespace AHT.LowerBound

variable {P Q Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {K : Channel Z U} {M : Problem P Z} {N : Problem Q Z} {r : ℝ}

theorem Transfer.toOne (H : Transfer K M N r) {rate : ℕ → ℝ} (h : M.riskToOne rate) :
    N.riskToOne rate := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨r*c,mul_pos H.pos hc,tendsto_of_tendsto_of_tendsto_of_le_of_le
    ht tendsto_const_nhds (fun n => ?_) (fun n =>
      (N.randomized_le_minimax n _).trans (N.minimax_le n _))⟩
  rw [mul_assoc]
  exact H.randomized _ _

structure Individual (M : Problem P Z) (s w : ℝ) : Prop where
  boundary : M.riskToOne (boundaryRate s w)
  dense : ∀ α : ℝ, α < 1 → M.randomBound (denseRate w) α
  threshold : CaiLow → M.riskToOne (thresholdRate s)

variable {d : ℕ} {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ξ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure (Bump.Point d)} {A : E →ₗ[ℝ] Bump.Point d → ℝ}
    {B τ C b R s w : ℝ} {H : Classes (Candidates X B)} (ht : τ ∈ Set.Ioo (0:ℝ) 1)

theorem individual (L : FiniteLevels μ H (originalRegular H ht ξ ν A C) τ s w)
    (hB : 0 < B) (hb : 0 < b) (hR : 0 < R) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hw : 0 < w) :
    Individual ((design d X B ht).problem H (regular H ht ξ ν A b R)) s w := by
  obtain ⟨a,ha,h₁,h₂⟩ := Replacement.choose hb hR hC
  let V : Replacement B τ a := ⟨hB,ht,ha⟩
  let T := V.transfer H (originalRegular H ht ξ ν A C) (regular H ht ξ ν A b R) (V.close h₁ h₂)
  exact ⟨T.toOne (boundary_limit H _ ht L.D_pos hw L.a_pos L.a_small L.cB_pos L.boundary),
    fun _ h => T.randomBound (L.dense.original ht hw h),
    fun h => T.toOne (threshold_limit H _ ht h L.D_pos hs L.cD_pos L.cT_pos L.η_pos
      L.η_small L.threshold)⟩

theorem individual_dense (L : DenseLevels μ H (originalRegular H ht ξ ν A C) τ w)
    (hB : 0 < B) (hb : 0 < b) (hR : 0 < R) (hC : 1 ≤ C) (hw : 0 < w)
    {α : ℝ} (hα : α < 1) :
    ((design d X B ht).problem H (regular H ht ξ ν A b R)).randomBound (denseRate w) α := by
  obtain ⟨a,ha,h₁,h₂⟩ := Replacement.choose hb hR hC
  let V : Replacement B τ a := ⟨hB,ht,ha⟩
  exact (V.transfer H _ _ (V.close h₁ h₂)).randomBound (L.original ht hw hα)

end AHT.LowerBound
