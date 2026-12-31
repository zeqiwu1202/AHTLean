import AHT.Common.Support.Blended
import AHT.Common.Support.Scan

/-! Choose the two mixture weights before the original law, resolution
and ill-posedness exponent. The same RES scan works for the whole family. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.Common.BRS
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ξ : Measure (Point d)} {D : Dictionary κ k (CubeL2 k)} {E : Dictionary θ d (CubeL2 d)}
    {β : ℝ} {J₀ : ℕ} {A B : CubeL2 k →L[ℝ] CubeL2 d}
    {S : Iso μ (uniformCube k)} {T : Iso ξ (uniformCube d)}
    {old : ProbabilityMeasure (Model.Obs d X) → Prop} {V : Set (Point k)}

theorem family_singular [NeZero k] (hpair : Paired D E A β J₀)
    (hb : ‖B‖ ≤ 1)
    (hi : ∀ n : ℕ, 0 < n → n ≤ J₀ →
      Function.Injective (Geometry.compress (D.frame n) (E.frame n) B))
    (ho : ∀ p, old p → Original S T V p) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ ω ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ s : Levels, J₀ ≤ s.volume k 0 → ∀ z : Contrasts D s, ∀ v : ℝ, ∀ hv : 0 ≤ v,
      (∀ i, B (z.φ i) = 0) → (∀ i, Off V (z.φ i)) →
      ∀ (ρ : Measure (Point d × Point k)) [IsProbabilityMeasure ρ],
      ρ.map Prod.fst = uniformCube d → ρ.map Prod.snd = uniformCube k →
      Represents ρ (Geometry.blend t (A.comp (z.damp hv).op) B) →
      ∀ {b τ C f L : ℝ} (N : Mixing b τ C f L ω),
      SpectralClass D E S T (Subtype.val (p := N.family (T.coupling S ρ) old))
        v c ((s.cover κ k : ℝ)^v) := by
  obtain ⟨t,ht,ω,hw,c,hc,h⟩ := uniform_mixing hpair hb hi
  refine ⟨t,ht,ω,hw,c,hc,?_⟩
  intro s hs z v hv hB hz ρ _ hw' hx' he b τ C f L N
  have hm : ∀ q : Subtype (N.family (T.coupling S ρ) old), Marginals q.val μ ξ := by
    rintro ⟨_,p,hp,rfl⟩
    exact (ho p hp).law.transform N (T.fst S hw') (T.snd S hx')
  refine ⟨NeZero.pos _,hv,hc,Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (s.cover_pos _ _)) _,hm,?_⟩
  rintro ⟨_,p,hp,rfl⟩
  let H := ho p hp
  change Good D E ((H.law.transform N (T.fst S hw') (T.snd S hx')).op S T) _ _ _
  rw [blended N S T hw' hx' H.law he]
  exact h s hs z v hv hB _ (H.law.contraction S T) (fun i => H.killed _ (hz i))

end AHT.Common.Support
