import AHT.Common.Support.Approx
import AHT.Common.Support.Moments
import AHT.Raw.Span

/-! Transfer the cube approximation bound to the actual span of the raw
instrument functions, hence also the separately whitened prefix. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {d κ n : ℕ} {X : Type} [MeasurableSpace X] {W : Set (Point d)}
    {B τ w C L M : ℝ} {K : Classes (Candidates X B)} {ht : τ ∈ Set.Ioo (0:ℝ) 1}
    {ρ : Measure (Model.Obs d X)} [IsProbabilityMeasure ρ] {hw : 1/2 < w}
    {F : Frame W} {E : BRS.Dictionary κ d (CubeL2 d)} (R : Representatives E L)

theorem cube_mem {p : ℝ} (hp : (d:ℝ) < 2*p) (e : CubeSpace hp) :
    MemLp (onCube hp e) 2 (uniformCube d) :=
  MemLp.of_bound (eval_measurable _ _ hp measurableSet_Icc measurable_id e).aestronglyMeasurable
    (constant hp * ‖e‖) (.of_forall fun x => eval_bound _ _ hp e x)

theorem span_bound {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {g : Z → BRS.Coords n} (h : Raw.SquareIntegrable μ g)
    (x : Lp ℝ 2 μ) (v : BRS.Coords n) :
    ‖x‖ - ‖(Raw.spanOf h).starProjection x‖ ≤ ‖x - Raw.linearForm h v‖ := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow (Set.range fun y : Raw.spanOf h => ‖x - y.val‖) from
    ⟨0,by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩) ⟨_,v,rfl⟩

theorem projected (hm : ρ.map Prod.fst = Uniform.law volume W)
    (hb : F.cubeBall hw K ht M ρ) (ha : CubeApprox E (order F.I.dimension hw) M C)
    (hn : 0 < n) (hs : Raw.SquareIntegrable ρ (R.basis F.chart.toIso n ∘ Prod.fst))
    {φ : Candidates X B} (hφ : φ ∈ K.restricted) :
    1/2 * ‖(design d X B ht).moment ρ φ‖ - C * (n:ℝ)^(-w) ≤
      ‖(Raw.spanOf hs).starProjection ((design d X B ht).moment ρ φ)‖ := by
  obtain ⟨e,he,heq,_⟩ := hb φ hφ
  let hp := order F.I.dimension hw
  let f := (cube_mem hp e).toLp _
  have hf : ⇑f =ᵐ[uniformCube d] onCube hp e := (cube_mem hp e).coeFn_toLp
  obtain ⟨y,hy⟩ := ha n hn e he f hf
  have hw' : MeasurePreserving Prod.fst ρ (Uniform.law volume W) := ⟨measurable_fst,hm⟩
  let h := F.chart.forward.comp hw'
  let I : CubeL2 d →ₗᵢ[ℝ] Lp ℝ 2 ρ := Lp.compMeasurePreservingₗᵢ ℝ _ h
  have hmom : (design d X B ht).moment ρ φ = I f := by
    apply Lp.ext
    refine ((design d X B ht).moment_ae ρ φ).trans (heq.symm.trans ?_)
    exact ((Lp.coeFn_compMeasurePreserving f h).trans (h.quasiMeasurePreserving.ae_eq hf)).symm
  have hcol : Raw.linearForm hs y = I (E.frame n y) := by
    apply Lp.ext
    refine (hs y).coeFn_toLp.trans (EventuallyEq.trans ?_
      (Lp.coeFn_compMeasurePreserving _ h).symm)
    filter_upwards [hw'.quasiMeasurePreserving.ae (R.evaluation F.chart.toIso y)] with z hz
    rw [real_inner_comm]
    exact hz
  rw [hmom]
  have hlow := span_bound hs (I f) y
  rw [hcol,← map_sub,I.norm_map,I.norm_map] at hlow
  rw [I.norm_map]
  linarith

end AHT.Common.Support
