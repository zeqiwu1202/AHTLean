import AHT.Power.FrameGraph

/-!
# Measurable completion and augmentation of observed frames

The completion is a single map on all rectangular matrices, including
zero matrices. Augmentation is a second map on the two input frames.
It always contains the retained frame. All choices are made before
specifying any law on the observations.
-/

namespace AHT.Power.MatrixOps
noncomputable section
open Module Spectral

variable {E F R Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]

private theorem chooseCompletion (hEF : finrank ℝ E ≤ finrank ℝ F) :
    ∃ f : (E →L[ℝ] F) → frames E F, Measurable f ∧
      ∀ T : E →L[ℝ] F, Set.range T ⊆ Set.range (asIso (f T)) := by
  refine ClosedChoice.exists_measurable
    (fun (T : E →L[ℝ] F) (V : frames E F) => Set.range T ⊆ Set.range (asIso V)) completion_closed ?_
  intro T
  obtain ⟨V,h⟩ := exists_completion hEF T
  exact ⟨asFrame V,h⟩

def completion (hEF : finrank ℝ E ≤ finrank ℝ F) (T : E →L[ℝ] F) : E →ₗᵢ[ℝ] F :=
  asIso ((chooseCompletion hEF).choose T)

theorem completion_spans (hEF : finrank ℝ E ≤ finrank ℝ F) (T : E →L[ℝ] F) :
    Set.range T ⊆ Set.range (completion hEF T) :=
  (chooseCompletion hEF).choose_spec.2 T

theorem measurable_completion (hEF : finrank ℝ E ≤ finrank ℝ F)
    {T : Ω → E →L[ℝ] F} (hT : Measurable T) :
    Measurable fun z => synth (completion hEF (T z)) :=
  measurable_subtype_coe.comp ((chooseCompletion hEF).choose_spec.1.comp hT)

set_option maxHeartbeats 600000 in
private theorem chooseAugment (hRE : finrank ℝ R ≤ finrank ℝ E) :
    ∃ f : frames E F × frames R F → frames E F, Measurable f ∧
      ∀ p : frames E F × frames R F, Selected (asIso p.1) (asIso p.2) (asIso (f p)) ∧
        Set.range (asIso p.2) ⊆ Set.range (asIso (f p)) := by
  refine ClosedChoice.exists_measurable (fun (p : frames E F × frames R F) (A : frames E F) =>
    Selected (asIso p.1) (asIso p.2) (asIso A) ∧ Set.range (asIso p.2) ⊆ Set.range (asIso A))
    augment_closed ?_
  intro p
  obtain ⟨A,ha,hb⟩ := exists_augment hRE (asIso p.1) (asIso p.2)
  exact ⟨asFrame A,ha,hb⟩

def augment (hRE : finrank ℝ R ≤ finrank ℝ E) (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) :
    E →ₗᵢ[ℝ] F :=
  asIso ((chooseAugment hRE).choose (asFrame V,asFrame B))

theorem augment_selected (hRE : finrank ℝ R ≤ finrank ℝ E)
    (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) : Selected V B (augment hRE V B) :=
  ((chooseAugment hRE).choose_spec.2 (asFrame V,asFrame B)).1

theorem augment_retains (hRE : finrank ℝ R ≤ finrank ℝ E)
    (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) : Set.range B ⊆ Set.range (augment hRE V B) :=
  ((chooseAugment hRE).choose_spec.2 (asFrame V,asFrame B)).2

theorem measurable_augment (hRE : finrank ℝ R ≤ finrank ℝ E)
    {V : Ω → E →ₗᵢ[ℝ] F} {B : Ω → R →ₗᵢ[ℝ] F}
    (hV : Measurable fun z => synth (V z)) (hB : Measurable fun z => synth (B z)) :
    Measurable fun z => synth (augment hRE (V z) (B z)) :=
  measurable_subtype_coe.comp ((chooseAugment hRE).choose_spec.1.comp
    ((measurable_asFrame hV).prodMk (measurable_asFrame hB)))

theorem measurable_selection (hRE : finrank ℝ R ≤ finrank ℝ E)
    (hEF : finrank ℝ E ≤ finrank ℝ F) {T : Ω → E →L[ℝ] F} {B : Ω → R →ₗᵢ[ℝ] F}
    (hT : Measurable T) (hB : Measurable fun z => synth (B z)) :
    ∃ V A : Ω → E →ₗᵢ[ℝ] F, Measurable (fun z => synth (V z)) ∧
      Measurable (fun z => synth (A z)) ∧ ∀ z,
      Set.range (T z) ⊆ Set.range (V z) ∧ Selected (V z) (B z) (A z) ∧
        Set.range (B z) ⊆ Set.range (A z) :=
  ⟨fun z => completion hEF (T z),fun z => augment hRE (completion hEF (T z)) (B z),
    measurable_completion hEF hT,measurable_augment hRE (measurable_completion hEF hT) hB,
    fun z => ⟨completion_spans hEF (T z),augment_selected hRE _ _,augment_retains hRE _ _⟩⟩

end
end AHT.Power.MatrixOps
