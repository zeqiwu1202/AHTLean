import AHT.Guided.EqualRange

/-! Equality of all pairwise score products, with no restrictions on
the common observed responses or on the restricted candidates. -/
noncomputable section
open MeasureTheory ContinuousLinearMap AHT.Raw AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
open scoped RealInnerProductSpace
namespace AHT.Guided
variable {Z : Type} [MeasurableSpace Z] {n j k r : ℕ}

theorem same_projector {U V : Space j →ₗᵢ[ℝ] Space k}
    (he : Set.range U = Set.range V) : projector U = projector V := by
  ext1 x
  apply characterize_proj U
  · rw [he]
    exact Set.mem_range_self (f := V) (analysisMap V x)
  · intro y hy
    exact inner_proj_mem V x (he ▸ hy)

theorem orthogonal_coordinates {U V : Space j →ₗᵢ[ℝ] Space k}
    (he : Set.range U = Set.range V) :
    ∃ O : Space j ≃ₗᵢ[ℝ] Space j, ∀ x, analysisMap U x = O (analysisMap V x) := by
  let A := (analysisMap U).comp (synth V)
  have hb : Function.Bijective A :=
    coordinates (T := synth V) (V := U) he.symm V.injective
  let O : Space j ≃ₗᵢ[ℝ] Space j :=
    { toLinearEquiv := LinearEquiv.ofBijective A.toLinearMap hb
      norm_map' := by
        intro y
        change ‖A y‖ = ‖y‖
        rw [← U.norm_map (A y)]
        change ‖projector U (V y)‖ = _
        rw [same_projector he, projector_synth, V.norm_map] }
  refine ⟨O, fun x => ?_⟩
  change analysisMap U x = analysisMap U (projector V x)
  rw [← same_projector he]
  exact (analysis_synth U _).symm

variable {P I X W : Type} [MeasurableSpace X] [MeasurableSpace W] {S : Scan P}
  {D : Design I X W Z} {U : System S X W} (q : U.Selection D)
  (f g : ∀ n : ℕ, ℕ → (Fin n → Z) → I) (z : Fin n → Z) (i : ℕ)

def coincides (U : System S X W) (D : Design I X W Z) (z : Fin n → Z) (i : ℕ) :=
  ∀ l, U.ψ (S.J n i) (D.x (z l)) = U.b (S.J n i) (D.w (z l))

theorem instrument_rotation (hx : coincides U D z i)
    (hk : Function.Injective (empirical (U.slot D n i).Y (U.slot D n i).Y z)) :
    ∃ O : Space (S.J n i) ≃ₗᵢ[ℝ] Space (S.J n i), ∀ w,
      (U.rule q f).instrument n i z w = O ((Direct.rule U D g).instrument n i z w) := by
  let η := includeFirst (S.more n i).le
  let d := U.slot D n i
  have ht (w : W) : analysisMap η (U.b (S.k n i) w) = U.b (S.J n i) w := by
    apply PiLp.ext
    intro a
    exact (prefix_apply _ _ _).trans (U.nested _ _ _ w a)
  have hs (l : Fin n) : d.X (z l) = first η d.Y (z l) :=
    (hx l).trans (ht _).symm
  have hr : Set.range d.ι ⊆ Set.range η := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(prefix_nested (U.le n i).le (S.more n i).le a).symm⟩
  have hN : (d.x z).N = (Direct.factor U D n i z).N := by
    have he : empirical d.X d.X z = empirical (U.b (S.J n i) ∘ D.w) (U.b (S.J n i) ∘ D.w) z :=
      empirical_eq z hx hx
    exact congrArg (fun M => Ring.inverse (Power.MatrixOps.root M)) he
  have he := selection_eq z η hs (q n i) hk hr
  have hv (w : W) : (Direct.rule U D g).instrument n i z w =
      adjoint (Root.columns η (d.k z) (d.x z)) ((d.k z).N (U.b (S.k n i) w)) := by
    rw [Root.recover _ _ _ hk,ht,hN]
    exact Direct.instrument_regular g i z w hk
  obtain ⟨O,hO⟩ := orthogonal_coordinates he
  refine ⟨O,fun w => ?_⟩
  rw [hv]
  change analysisMap ((q n i).A z) ((d.kA z).N (U.b (S.k n i) w)) = _
  rw [d.kN_eq z hk]
  exact hO _

theorem prefix_inner (hx : coincides U D z i)
    (hk : Function.Injective (empirical (U.slot D n i).Y (U.slot D n i).Y z))
    (h : I) (l m : Fin n) :
    ⟪(U.rule q f).scores i z h l,(U.rule q f).scores i z h m⟫ =
    ⟪(Direct.rule U D g).scores i z h l,(Direct.rule U D g).scores i z h m⟫ := by
  obtain ⟨O,hO⟩ := instrument_rotation q f g z i hx hk
  simp only [Rule.scores,real_inner_smul_left,real_inner_smul_right,hO,O.inner_map_map]

end AHT.Guided
