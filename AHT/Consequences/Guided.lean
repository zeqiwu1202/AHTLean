import AHT.Consequences.Observation
import AHT.Geometry.Selection

/-! # Projection of the conditional means and their singular directions

T denotes the transpose of the displayed J by K cross moment. Its
positive singular triplets have left vectors in the K-dimensional space.
-/

namespace AHT.Consequences.Drift
noncomputable section

open MeasureTheory Spectral Covariance ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem singular_frame {T : E →L[ℝ] F} (hi : Function.Injective T) :
    ∃ (V : E →ₗᵢ[ℝ] F) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (σ : Fin (Module.finrank ℝ E) → ℝ),
      Set.range T = Set.range V ∧ Orthonormal ℝ (V ∘ e) ∧ Antitone σ ∧
      ∀ i, 0 < σ i ∧ T (e i) = σ i • V (e i) ∧ adjoint T (V (e i)) = σ i • e i := by
  obtain ⟨V,D,hd,hb,_,hT,hV⟩ := polar hi
  let e := hd.isSymmetric.eigenvectorBasis rfl
  let σ := hd.isSymmetric.eigenvalues rfl
  have he (i) : D (e i) = σ i • e i := hd.isSymmetric.apply_eigenvectorBasis rfl i
  refine ⟨V,e,σ,hV,V.orthonormal_comp_iff.mpr e.orthonormal,
    hd.isSymmetric.eigenvalues_antitone rfl,fun i => ⟨?_,?_,?_⟩⟩
  · refine lt_of_le_of_ne (hd.toLinearMap.nonneg_eigenvalues rfl i) ?_
    intro hz
    have h0 : e i = 0 := hb.1 (by rw [he,← show 0 = σ i from hz,zero_smul,map_zero])
    exact e.orthonormal.ne_zero i h0
  · rw [hT,comp_apply,he,map_smul]
    rfl
  · rw [hT,adjoint_comp,comp_apply,show adjoint D = D from hd.isSelfAdjoint.star_eq]
    change D (analysisMap V (V (e i))) = _
    rw [analysis_synth,he]

variable {A G : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [FiniteDimensional ℝ E] in
theorem projected (U : E →ₗᵢ[ℝ] A) (B : F →ₗᵢ[ℝ] G) (T : A →L[ℝ] G) (a : E) :
    projector B (T (U a)) = B (compression U B T a) := rfl

theorem projected_span (U : E →ₗᵢ[ℝ] A) (B : F →ₗᵢ[ℝ] G) (T : A →L[ℝ] G)
    {V : E →ₗᵢ[ℝ] F} (hi : Function.Injective (compression U B T))
    (hV : Set.range (compression U B T) ⊆ Set.range V) :
    Set.range (fun a => projector B (T (U a))) = Set.range (B ∘ V) := by
  simp only [projected]
  change Set.range (B ∘ (compression U B T)) = _
  rw [Set.range_comp,Set.range_comp,full_range hi hV]

variable {X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {μ : Measure Z} [IsProbabilityMeasure μ] {ρ : Measure X} {ξ : Measure W}
    {x : Z → X} {w : Z → W} {ψ : X → E} {b : W → F} {v : ℝ}
    (hx : MeasurePreserving x μ ρ) (hw : MeasurePreserving w μ ξ)
    (hψ : White μ (ψ ∘ x) v) (hb : White μ (b ∘ w) v)
    (U : E →ₗᵢ[ℝ] Lp ℝ 2 ρ) (B : F →ₗᵢ[ℝ] Lp ℝ 2 ξ)
    (hU : ∀ a, ⇑(U a) =ᵐ[ρ] fun t => ⟪ψ t,a⟫)
    (hB : ∀ a, ⇑(B a) =ᵐ[ξ] fun t => ⟪b t,a⟫)

include hψ hb hU hB

theorem projected_means (a : E) :
    ⇑(projector B (conditional hx hw (U a))) =ᵐ[ξ]
      fun t => ⟪adjoint (cross μ (ψ ∘ x) (b ∘ w)) (b t),a⟫ := by
  rw [projected,← cross_compression hx hw hψ hb U B hU hB]
  refine (hB _).trans (.of_forall fun t => ?_)
  exact (adjoint_inner_left _ _ _).symm

theorem guided_basis (hmin : 0 < minStretch (cross μ (ψ ∘ x) (b ∘ w))) :
    ∃ (V : E →ₗᵢ[ℝ] F) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (σ : Fin (Module.finrank ℝ E) → ℝ),
      Set.range (fun a => projector B (conditional hx hw (U a))) = Set.range (B ∘ V) ∧
      Orthonormal ℝ (B ∘ V ∘ e) ∧ Antitone σ ∧
      ∀ i, 0 < σ i ∧ cross μ (ψ ∘ x) (b ∘ w) (e i) = σ i • V (e i) ∧
        adjoint (cross μ (ψ ∘ x) (b ∘ w)) (V (e i)) = σ i • e i := by
  have hi := injective_of_pos _ hmin
  obtain ⟨V,e,σ,hV,hON,hσ,hs⟩ := singular_frame hi
  refine ⟨V,e,σ,?_,B.orthonormal_comp_iff.mpr hON,hσ,hs⟩
  rw [cross_compression hx hw hψ hb U B hU hB] at hi hV
  exact projected_span U B _ hi hV.le

end
end AHT.Consequences.Drift
