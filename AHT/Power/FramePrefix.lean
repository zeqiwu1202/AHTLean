import AHT.Power.FrameChoice

/-!
# A measurable augmentation with the retained columns in fixed positions

For an isometric coordinate inclusion ι, impose the stronger constraint
Aι = B. The remaining columns then span orthonormal directions from V
annihilated by Bᵀ. This holds also at zero or repeated singular values.
-/

namespace AHT.Power.MatrixOps
noncomputable section
open Module Spectral
open scoped InnerProductSpace

variable {E F R Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [FiniteDimensional ℝ R]

theorem exists_prefix (ι : R →ₗᵢ[ℝ] E) (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) :
    ∃ A : E →ₗᵢ[ℝ] F, Selected V B A ∧ ∀ r, A (ι r) = B r := by
  let L := LinearMap.range B.toLinearMap
  let U := LinearMap.range V.toLinearMap
  let M := LinearMap.range ι.toLinearMap
  let N := Mᗮ
  have hd : finrank ℝ N ≤ finrank ℝ ↥(U ⊓ Lᗮ) := by
    have h₀ : finrank ℝ U = finrank ℝ E :=
      LinearMap.finrank_range_of_inj (f := V.toLinearMap) V.injective
    have h₁ : finrank ℝ L = finrank ℝ R :=
      LinearMap.finrank_range_of_inj (f := B.toLinearMap) B.injective
    have h₂ : finrank ℝ M = finrank ℝ R :=
      LinearMap.finrank_range_of_inj (f := ι.toLinearMap) ι.injective
    have hm : finrank ℝ M + finrank ℝ N = finrank ℝ E := M.finrank_add_finrank_orthogonal
    have hu := U.finrank_sup_add_finrank_inf_eq Lᗮ
    have hl := L.finrank_add_finrank_orthogonal
    have hh := (U ⊔ Lᗮ).finrank_le
    omega
  obtain ⟨D,_,hD⟩ := intermediate_frame (L := ⊥) bot_le (by rw [finrank_bot]; exact Nat.zero_le _) hd
  let Q : E →ₗ[ℝ] N := (residual ι).toLinearMap.codRestrict N (by
    intro x
    refine (M.mem_orthogonal' _).mpr ?_
    rintro _ ⟨r,rfl⟩
    exact residual_orthogonal ι x r)
  have ho (x : N) (r : R) : inner ℝ (D x) (B r) = 0 :=
    (L.mem_orthogonal' _).mp (hD (Set.mem_range_self x)).2 _ ⟨r,rfl⟩
  let A : E →ₗᵢ[ℝ] F :=
    ⟨(D.toLinearMap.comp Q) + (B.toLinearMap.comp (analysisMap ι).toLinearMap),by
      intro x
      change ‖D (Q x) + B (analysisMap ι x)‖ = ‖x‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_add_sq_real,ho,D.norm_map,B.norm_map,mul_zero,add_zero]
      exact split_norm ι x⟩
  refine ⟨A,?_,?_⟩
  · intro x
    obtain ⟨v,hv⟩ := (hD (Set.mem_range_self (Q x))).1
    change V v = D (Q x) at hv
    refine ⟨analysisMap ι x,v,?_,?_⟩
    · rw [hv]
      exact (analysis_zero B _).mpr (ho _)
    · rw [hv]
      exact add_comm _ _
  · intro r
    have he : Q (ι r) = 0 := Subtype.ext (residual_synth ι r)
    change D (Q (ι r)) + B (analysisMap ι (ι r)) = _
    rw [he,map_zero,zero_add,analysis_synth]

theorem prefix_closed (ι : R →ₗᵢ[ℝ] E) :
    IsClosed {p : (frames E F × frames R F) × frames E F |
      Selected (asIso p.1.1) (asIso p.1.2) (asIso p.2) ∧
        ∀ r, asIso p.2 (ι r) = asIso p.1.2 r} := by
  let X := (frames E F × frames R F) × frames E F
  have he : {p : X | Selected (asIso p.1.1) (asIso p.1.2) (asIso p.2) ∧
        ∀ r, asIso p.2 (ι r) = asIso p.1.2 r} =
      {p : X | Selected (asIso p.1.1) (asIso p.1.2) (asIso p.2) ∧
        Set.range (asIso p.1.2) ⊆ Set.range (asIso p.2)} ∩
        {p : X | ∀ r, asIso p.2 (ι r) = asIso p.1.2 r} := by
    ext p
    refine ⟨fun ⟨h,hp⟩ => ⟨⟨h,?_⟩,hp⟩,fun ⟨⟨h,_⟩,hp⟩ => ⟨h,hp⟩⟩
    rintro _ ⟨r,rfl⟩
    exact ⟨ι r,hp r⟩
  rw [he]
  refine augment_closed.inter ?_
  rw [Set.setOf_forall]
  refine isClosed_iInter fun r => ?_
  exact isClosed_eq ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const)
    ((continuous_subtype_val.comp continuous_fst.snd).clm_apply continuous_const)

set_option maxHeartbeats 600000 in
private theorem choosePrefix (ι : R →ₗᵢ[ℝ] E) :
    ∃ f : frames E F × frames R F → frames E F, Measurable f ∧
      ∀ p : frames E F × frames R F, Selected (asIso p.1) (asIso p.2) (asIso (f p)) ∧
        ∀ r, asIso (f p) (ι r) = asIso p.2 r := by
  refine ClosedChoice.exists_measurable (fun (p : frames E F × frames R F) (A : frames E F) =>
    Selected (asIso p.1) (asIso p.2) (asIso A) ∧ ∀ r, asIso A (ι r) = asIso p.2 r)
    (prefix_closed ι) ?_
  intro p
  obtain ⟨A,ha,hb⟩ := exists_prefix ι (asIso p.1) (asIso p.2)
  exact ⟨asFrame A,ha,hb⟩

def withPrefix (ι : R →ₗᵢ[ℝ] E) (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) :
    E →ₗᵢ[ℝ] F :=
  asIso ((choosePrefix ι).choose (asFrame V,asFrame B))

theorem withPrefix_selected (ι : R →ₗᵢ[ℝ] E)
    (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) : Selected V B (withPrefix ι V B) :=
  ((choosePrefix ι).choose_spec.2 (asFrame V,asFrame B)).1

theorem withPrefix_apply (ι : R →ₗᵢ[ℝ] E)
    (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F) (r : R) : withPrefix ι V B (ι r) = B r :=
  ((choosePrefix ι).choose_spec.2 (asFrame V,asFrame B)).2 r

theorem measurable_withPrefix (ι : R →ₗᵢ[ℝ] E)
    {V : Ω → E →ₗᵢ[ℝ] F} {B : Ω → R →ₗᵢ[ℝ] F}
    (hV : Measurable fun z => synth (V z)) (hB : Measurable fun z => synth (B z)) :
    Measurable fun z => synth (withPrefix ι (V z) (B z)) :=
  measurable_subtype_coe.comp ((choosePrefix ι).choose_spec.1.comp
    ((measurable_asFrame hV).prodMk (measurable_asFrame hB)))

/-- On the coordinates orthogonal to the prefix, the chosen columns
are V times an orthonormal family of right null vectors of BᵀV. -/
theorem prefix_decomposition (ι : R →ₗᵢ[ℝ] E) (V : E →ₗᵢ[ℝ] F)
    (B : R →ₗᵢ[ℝ] F) {A : E →ₗᵢ[ℝ] F} (ha : Selected V B A)
    (hp : ∀ r, A (ι r) = B r) :
    ∃ U : (LinearMap.range ι.toLinearMap)ᗮ →ₗᵢ[ℝ] E, ∀ x,
      A x.val = V (U x) ∧ analysisMap B (V (U x)) = 0 := by
  let N := (LinearMap.range ι.toLinearMap)ᗮ
  have hb (x : N) : analysisMap B (A x.val) = 0 := by
    refine (analysis_zero B _).mpr fun r => ?_
    rw [← hp,A.inner_map_map]
    exact ((LinearMap.range ι.toLinearMap).mem_orthogonal' _).mp x.property _ ⟨r,rfl⟩
  have hv (x : N) : V (analysisMap V (A x.val)) = A x.val := by
    have h := (selected_iff V B A).mp ha x.val
    have hzero : projector B (A x.val) = 0 := by rw [projector,ContinuousLinearMap.comp_apply,hb,map_zero]
    rw [hzero,sub_zero] at h
    exact h
  let U : N →ₗᵢ[ℝ] E :=
    ⟨(analysisMap V).toLinearMap.comp (A.toLinearMap.comp N.subtype),by
      intro x
      change ‖analysisMap V (A x.val)‖ = ‖x‖
      rw [← V.norm_map, hv,A.norm_map]
      rfl⟩
  refine ⟨U,fun x => ⟨(hv x).symm,?_⟩⟩
  change analysisMap B (V (analysisMap V (A x.val))) = 0
  rw [hv,hb]

/- Express the remaining columns in guided coordinates. Here κ can
be the fixed inclusion of the last J-r standard basis vectors. -/
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

def nullColumns (κ : S →ₗᵢ[ℝ] E) (V A : E →ₗᵢ[ℝ] F) : S →L[ℝ] E :=
  (analysisMap V).comp ((synth A).comp (synth κ))

theorem nullColumns_spec (ι : R →ₗᵢ[ℝ] E) (κ : S →ₗᵢ[ℝ] E)
    (hk : ∀ x, analysisMap ι (κ x) = 0) (V : E →ₗᵢ[ℝ] F) (B : R →ₗᵢ[ℝ] F)
    {A : E →ₗᵢ[ℝ] F} (ha : Selected V B A) (hp : ∀ r, A (ι r) = B r) (x : S) :
    ‖nullColumns κ V A x‖ = ‖x‖ ∧ V (nullColumns κ V A x) = A (κ x) ∧
      analysisMap B (V (nullColumns κ V A x)) = 0 := by
  obtain ⟨U,hu⟩ := prefix_decomposition ι V B ha hp
  have hx : κ x ∈ (LinearMap.range ι.toLinearMap)ᗮ := by
    refine (Submodule.mem_orthogonal' _ _).mpr ?_
    rintro _ ⟨r,rfl⟩
    exact (analysis_zero ι _).mp (hk x) r
  obtain ⟨he,hz⟩ := hu ⟨κ x,hx⟩
  change A (κ x) = V _ at he
  have ht : nullColumns κ V A x = U ⟨κ x,hx⟩ := by
    change analysisMap V (A (κ x)) = _
    rw [he,analysis_synth]
  rw [ht]
  exact ⟨(U.norm_map _).trans (κ.norm_map x),he.symm,hz⟩

theorem measurable_nullColumns [FiniteDimensional ℝ S] (κ : S →ₗᵢ[ℝ] E)
    {V A : Ω → E →ₗᵢ[ℝ] F} (hv : Measurable fun z => synth (V z))
    (ha : Measurable fun z => synth (A z)) :
    Measurable fun z => nullColumns κ (V z) (A z) :=
  measurable_comp (measurable_adjoint hv) (measurable_comp ha measurable_const)

end
end AHT.Power.MatrixOps
