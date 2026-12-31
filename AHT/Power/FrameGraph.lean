import AHT.Power.FrameExistence
import AHT.Power.MeasurableSelection

/-!
# Compact sets of frames and closed selection constraints

A frame is represented by its synthesis operator. The condition
`Selected V B A` is equivalent to a continuous projector equality, even
when the overlap of the two input spaces has deficient rank.
-/

namespace AHT.Power.MatrixOps
noncomputable section
open Module Spectral ContinuousLinearMap

variable {E F R : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]

def frames (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  {A : E →L[ℝ] F | ∀ x, ‖A x‖ = ‖x‖}

theorem frames_compact : IsCompact (frames E F) := by
  refine (isCompact_closedBall (0 : E →L[ℝ] F) 1).of_isClosed_subset ?_ ?_
  · rw [frames,Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_id.clm_apply continuous_const).norm continuous_const
  · intro A hA
    rw [Metric.mem_closedBall,dist_zero_right]
    exact A.opNorm_le_bound zero_le_one fun x => by rw [one_mul,hA x]

scoped instance framesCompact : CompactSpace ↥(frames E F) :=
  isCompact_iff_compactSpace.mp frames_compact

def asFrame (U : E →ₗᵢ[ℝ] F) : frames E F := ⟨synth U,U.norm_map⟩

def asIso (U : frames E F) : E →ₗᵢ[ℝ] F :=
  ⟨U.val.toLinearMap,U.property⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem synth_asIso (U : frames E F) : synth (asIso U) = U.val := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem asIso_asFrame (U : E →ₗᵢ[ℝ] F) : asIso (asFrame U) = U := rfl

theorem continuous_projector : Continuous fun U : frames E F => projector (asIso U) :=
  continuous_subtype_val.clm_comp (adjoint.continuous.comp continuous_subtype_val)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem measurable_asFrame {Ω : Type*} [MeasurableSpace Ω] {V : Ω → E →ₗᵢ[ℝ] F}
    (hV : Measurable fun z => synth (V z)) : Measurable fun z => asFrame (V z) :=
  hV.subtype_mk

omit [FiniteDimensional ℝ R] in
theorem spans_iff (T : R →L[ℝ] F) (U : E →ₗᵢ[ℝ] F) :
    Set.range T ⊆ Set.range U ↔ ∀ x, projector U (T x) = T x := by
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h (Set.mem_range_self x)
    rw [← hy,projector_synth]
  · rintro h _ ⟨x,rfl⟩
    exact ⟨analysisMap U (T x),h x⟩

theorem selected_iff (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (A : E →ₗᵢ[ℝ] F) :
    Selected V B A ↔ ∀ x, projector V (A x - projector B (A x)) =
      A x - projector B (A x) := by
  constructor
  · intro h x
    obtain ⟨u,v,hv,hx⟩ := h x
    have h0 : projector B (V v) = 0 := by rw [projector,comp_apply,hv,map_zero]
    rw [hx,map_add,projector_synth,h0,add_zero,add_sub_cancel_left,projector_synth]
  · intro h x
    let y := A x - projector B (A x)
    have hy : V (analysisMap V y) = y := h x
    refine ⟨analysisMap B (A x),analysisMap V y,?_,?_⟩
    · rw [hy]
      change analysisMap B (A x - B (analysisMap B (A x))) = 0
      rw [map_sub,analysis_synth,sub_self]
    · rw [hy]
      change A x = projector B (A x) + (A x - projector B (A x))
      abel

theorem completion_closed : IsClosed {p : (E →L[ℝ] F) × frames E F |
    Set.range p.1 ⊆ Set.range (asIso p.2)} := by
  simp only [spans_iff,Set.setOf_forall]
  refine isClosed_iInter fun x => ?_
  have ht : Continuous fun p : (E →L[ℝ] F) × frames E F => p.1 x :=
    continuous_fst.clm_apply continuous_const
  exact isClosed_eq ((continuous_projector.comp continuous_snd).clm_apply ht) ht

theorem augment_closed : IsClosed {p : (frames E F × frames R F) × frames E F |
    Selected (asIso p.1.1) (asIso p.1.2) (asIso p.2) ∧
      Set.range (asIso p.1.2) ⊆ Set.range (asIso p.2)} := by
  let X := (frames E F × frames R F) × frames E F
  have hv : Continuous fun p : X => projector (asIso p.1.1) :=
    continuous_projector.comp continuous_fst.fst
  have hb : Continuous fun p : X => projector (asIso p.1.2) :=
    continuous_projector.comp continuous_fst.snd
  have ha : Continuous fun p : X => projector (asIso p.2) :=
    continuous_projector.comp continuous_snd
  rw [Set.setOf_and]
  apply IsClosed.inter
  · simp only [selected_iff,Set.setOf_forall]
    refine isClosed_iInter fun x => ?_
    have h : Continuous fun p : X => asIso p.2 x :=
      (continuous_subtype_val.comp continuous_snd).clm_apply continuous_const
    have h' := h.sub (hb.clm_apply h)
    exact isClosed_eq (hv.clm_apply h') h'
  · have he : {p : X | Set.range (asIso p.1.2) ⊆ Set.range (asIso p.2)} =
        {p : X | ∀ x, projector (asIso p.2) (asIso p.1.2 x) = asIso p.1.2 x} :=
      Set.ext fun p => spans_iff (synth (asIso p.1.2)) (asIso p.2)
    rw [he,Set.setOf_forall]
    refine isClosed_iInter fun x => ?_
    have h : Continuous fun p : X => (synth (asIso p.1.2)) x :=
      (continuous_subtype_val.comp continuous_fst.snd).clm_apply continuous_const
    exact isClosed_eq (ha.clm_apply h) h

end
end AHT.Power.MatrixOps
