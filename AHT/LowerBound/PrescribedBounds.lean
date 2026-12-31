import AHT.LowerBound.Combined
import AHT.LowerBound.ReplacementDensity

/-! A linear realization of a normed function space supplies versions of
the conditional moments. The scalar argument is valid for any such space.
Marginal absolute continuity is relative to fixed reference measures. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d : ℕ} {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B τ r C b R s w α : ℝ} (K : Classes (Candidates X B)) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (ξ : Measure X) (ν : Measure (Point d)) (A : E →ₗ[ℝ] Point d → ℝ)

def marginals (ξ : Measure X) (ν : Measure (Point d)) (ρ : Measure (Model.Obs d X)) :=
  ρ.map (fun z => z.2.1) ≪ ξ ∧ ρ.map Prod.fst ≪ ν

def momentBall (R : ℝ) (ρ : Measure (Model.Obs d X)) :=
  ∀ h ∈ K.restricted, ∃ f : E, ‖f‖ ≤ R ∧ Measurable (A f) ∧
    (A f ∘ Prod.fst) =ᵐ[ρ]
      ρ[(design d X B ht).score h | (design d X B ht).info]

def originalRegular (C : ℝ) (p : ProbabilityMeasure (Model.Obs d X)) :=
  marginals ξ ν p ∧ Nonempty (ObservationDensity (p : Measure (Model.Obs d X)) C) ∧
    momentBall K ht A C p

def regular (b R : ℝ) (p : ProbabilityMeasure (Model.Obs d X)) :=
  marginals ξ ν p ∧ Nonempty ((design d X B ht).ConditionalDensity (p : Measure _) b) ∧
    momentBall K ht A R p

namespace Replacement
variable {K ht ξ ν A} (H : Replacement B τ r)

theorem ball {ρ : Measure (Model.Obs d X)} [IsProbabilityMeasure ρ]
    (hR : r * C ≤ R) (h : momentBall K H.level A C ρ) :
    momentBall K H.level A R ((H.channel d X).law ρ) := by
  intro φ hφ
  obtain ⟨f,hf,hm,he⟩ := h φ hφ
  obtain ⟨g,hg,eq⟩ := H.factor ρ φ
  rw [eq] at he
  have hmap : A f =ᵐ[ρ.map Prod.fst] g :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hm hg)).mpr he
  rw [← (H.projection ρ).map_eq] at hmap
  have hnew := ae_of_ae_map measurable_fst.aemeasurable hmap
  refine ⟨r • f,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos H.keep.1]
    exact (mul_le_mul_of_nonneg_left hf H.keep.1.le).trans hR
  · rw [map_smul]
    exact (measurable_const (a := r)).smul hm
  refine Filter.EventuallyEq.trans ?_ (H.conditional ρ φ)
  rw [map_smul,eq]
  filter_upwards [hnew] with z hz
  exact congrArg (r • ·) hz

theorem close (hb : r * (C+1) ≤ b) (hR : r * C ≤ R)
    (p : (H.model d X).admissible K (originalRegular K H.level ξ ν A C)) :
    regular K H.level ξ ν A b R
      ⟨(H.channel d X).law (p.val : Measure (Model.Obs d X)),inferInstance⟩ := by
  obtain ⟨⟨hx,hw⟩,⟨F⟩,h⟩ := p.property.1
  refine ⟨?_,⟨(H.density F hb).coreDensity H.level B⟩,H.ball hR h⟩
  change marginals ξ ν ((H.channel d X).law (p.val : Measure (Model.Obs d X)))
  unfold marginals
  rw [H.invariant _ (g := fun z : Model.Obs d X => z.2.1)
      (measurable_fst.comp measurable_snd) (fun _ _ => rfl),
    (H.projection _).map_eq]
  exact ⟨hx,hw⟩

end Replacement

variable {K ξ ν A} {μ : Measure X} [IsProbabilityMeasure μ]

theorem prescribed_dense
    (L : DenseLevels μ K (originalRegular K ht ξ ν A C) τ w)
    (hB : 0 < B) (hb : 0 < b) (hR : 0 < R) (hC : 1 ≤ C) (hw : 0 < w) (hα : α < 1) :
    ((design d X B ht).problem K (regular K ht ξ ν A b R)).lowerBound (denseRate w) α := by
  obtain ⟨r,hr,h₁,h₂⟩ := Replacement.choose hb hR hC
  have H : Replacement B τ r := ⟨hB,ht,hr⟩
  exact dense_lower H L hw hα (H.close h₁ h₂)

theorem prescribed_finite
    (L : FiniteLevels μ K (originalRegular K ht ξ ν A C) τ s w)
    (hB : 0 < B) (hb : 0 < b) (hR : 0 < R) (hC : 1 ≤ C)
    (h : CaiLow) (hs : 0 ≤ s) (hw : 0 < w) (hα : α < 1) :
    ((design d X B ht).problem K (regular K ht ξ ν A b R)).lowerBound (lowerRate s w) α := by
  obtain ⟨r,hr,h₁,h₂⟩ := Replacement.choose hb hR hC
  have H : Replacement B τ r := ⟨hB,ht,hr⟩
  exact finite_lower H L h hs hw hα (H.close h₁ h₂)

end AHT.LowerBound
