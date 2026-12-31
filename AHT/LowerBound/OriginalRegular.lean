import AHT.LowerBound.PrescribedBounds
import AHT.LowerBound.OriginalDensity

/-! Reduce admissibility of the original laws to bounds on the deterministic
instrument functions computed in the two moment formulae. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d J : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C b : ℝ} {ν : Measure (Point d)} {A : E →ₗ[ℝ] Point d → ℝ}

def ObservationDensity.mono {ρ : Measure (Model.Obs d X)}
    (F : ObservationDensity ρ b) (h : b ≤ C) : ObservationDensity ρ C where
  f := F.f
  measurable := F.measurable
  bounds z := ⟨(F.bounds z).1,(F.bounds z).2.trans h⟩
  integrable := F.integrable
  mass := F.mass
  disintegrate := F.disintegrate

theorem Grid.law_ac (G : Grid d J) (h : volume.restrict G.domain ≪ ν) : G.law ≪ ν :=
  h.smul_left _

/-- A measurable realization whose norm in E is at most b.
Pointwise identification outside the instrument support is unnecessary. -/
def Represented (A : E →ₗ[ℝ] Point d → ℝ) (ν : Measure (Point d))
    (g : Point d → ℝ) (b : ℝ) :=
  ∃ f : E, ‖f‖ ≤ b ∧ Measurable (A f) ∧ A f =ᵐ[ν] g

variable [IsProbabilityMeasure μ] {P : Model d J μ} {K : Classes P.Functions}

theorem Model.original_regular (h : P.Functions) (hx : μ ≪ ξ) (hw : volume.restrict P.G.domain ≪ ν)
    (hc : max 1 (3*P.c/2) ≤ C)
    (ha : ∀ φ ∈ K.restricted, Represented A P.G.law (P.moment h.val φ.val) C) :
    originalRegular K ⟨P.τ₀,P.τ₁⟩ ξ ν A C ⟨P.obsLaw h,inferInstance⟩ := by
  have hX : (P.obsLaw h).map (fun z => z.2.1) = μ := by
    rw [show (fun z : Model.Obs d X => z.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd]
    exact P.joint_X h.property
  refine ⟨?_,⟨(P.originalDensity h).mono hc⟩,?_⟩
  · change marginals ξ ν (P.obsLaw h)
    unfold marginals
    rw [hX,(P.projection h).map_eq]
    exact ⟨hx,P.G.law_ac hw⟩
  intro φ hφ
  obtain ⟨f,hf,hm,he⟩ := ha φ hφ
  exact ⟨f,hf,hm,((P.projection h).quasiMeasurePreserving.ae_eq he).trans
    (P.conditional_expectation h φ)⟩

namespace Threshold.Setting
variable {L : ℕ} {Q : Pair L} {cD : ℝ} (F : Setting P Q cD)
    {θ : Fin J → ℝ}

theorem original_regular (hθ : Box θ) (hx : μ ≪ ξ) (hw : volume.restrict P.G.domain ≪ ν)
    (hc : max 1 (3*P.c/2) ≤ C)
    (ha : ∀ φ ∈ K.restricted, Represented A P.G.law (F.moment θ φ) C) :
    originalRegular K ⟨P.τ₀,P.τ₁⟩ ξ ν A C ⟨F.law θ,inferInstance⟩ := by
  have hX : (F.law θ).map (fun z => z.2.1) = μ :=
    (measurePreserving_snd.comp (F.product_design hθ)).map_eq
  refine ⟨?_,⟨(F.originalDensity hθ).mono hc⟩,?_⟩
  · change marginals ξ ν (F.law θ)
    unfold marginals
    rw [hX,(F.projection hθ).map_eq]
    exact ⟨hx,P.G.law_ac hw⟩
  intro φ hφ
  obtain ⟨f,hf,hm,he⟩ := ha φ hφ
  exact ⟨f,hf,hm,((F.projection hθ).quasiMeasurePreserving.ae_eq he).trans
    (F.conditional_expectation hθ φ)⟩

end Threshold.Setting
end AHT.LowerBound
