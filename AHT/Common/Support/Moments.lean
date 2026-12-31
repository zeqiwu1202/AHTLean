import AHT.Common.Support.Frame

/-! Uniform H^p bounds on the observed instrument domain and on its
unit cube. The assertion on the cube applies to every measurable version
of the conditional moment. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support

variable {d m r : ℕ} {X : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {W : Set (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w C f M ω : ℝ} {H : Baseline Q B τ} {K : Classes (Candidates X B)}
    {π : Measure (Point d × X)} [IsProbabilityMeasure π]
    {q : ProbabilityMeasure (Model.Obs d X)}

namespace Frame
variable (F : Frame W) (hw : 1/2 < w) (K : Classes (Candidates X B)) (ht : τ ∈ Set.Ioo (0:ℝ) 1)

def cubeBall (M : ℝ) (ρ : Measure (Model.Obs d X)) :=
  ∀ φ ∈ K.restricted, ∃ e : CubeSpace (order F.I.dimension hw), ‖e‖ ≤ M ∧
    (F.target hw e ∘ Prod.fst) =ᵐ[ρ] ρ[(design d X B ht).score φ | (design d X B ht).info] ∧
    ∀ g : Point d → ℝ, Measurable g →
      (g ∘ Prod.fst) =ᵐ[ρ] ρ[(design d X B ht).score φ | (design d X B ht).info] →
      (g ∘ F.chart.invFun) =ᵐ[uniformCube d] onCube (order F.I.dimension hw) e

variable {F hw K ht}

theorem cube_of_moment {ρ : Measure (Model.Obs d X)}
    (hW : ρ.map Prod.fst = Uniform.law volume W)
    (h : momentBall K ht (F.target hw) M ρ) : F.cubeBall hw K ht M ρ := by
  intro φ hφ
  obtain ⟨e,he,hm,ha⟩ := h φ hφ
  refine ⟨e,he,ha,?_⟩
  intro g hg hq
  have heq : g =ᵐ[ρ.map Prod.fst] F.target hw e :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hg hm)).mpr (hq.trans ha.symm)
  rw [hW] at heq
  filter_upwards [F.chart.backward.quasiMeasurePreserving.ae_eq heq,F.chart.right] with y hy hz
  change g (F.chart.invFun y) = onCube _ e y
  change g (F.chart.invFun y) = onCube _ e (F.chart.toFun (F.chart.invFun y)) at hy
  rwa [hz] at hy

variable [IsProbabilityMeasure μ] (F : Frame W) (P : Window U) (hw : 1/2 < w)

def cubeEnvelope (H : Baseline Q B τ) :=
  (F.domain P).envelope H (Bounds.all F.Y F.R F.S w)

theorem generated (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s)
    (hX : π.map Prod.snd = μ) (hW : π.map Prod.fst = Uniform.law volume W)
    (hc : F.cubeEnvelope (w := w) P H ≤ C) (N : Mixing B τ C f M ω)
    (hq : N.family π (Generated (F.domain P) H s w) q) :
    (q : Measure (Model.Obs d X)).map Prod.fst = Uniform.law volume W ∧
    F.cubeBall hw K H.level M q := by
  have ho := Generated.originals (F.cubeControl P hw Q hs hr) H K
    (Measure.AbsolutelyContinuous.rfl (μ := μ)) hc π hX hW
  have hreg := N.valid ho hq
  have hm : (q : Measure (Model.Obs d X)).map Prod.fst = Uniform.law volume W := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact (Fresh.same_w N.R π N.weight p (ho.w p hp)).trans hp.w_law
  exact ⟨hm,cube_of_moment hm hreg.2.2⟩

end Frame
end AHT.Common.Support
