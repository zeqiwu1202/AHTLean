import AHT.Common.Support.Separated
import AHT.Common.Support.Realization
import AHT.Common.Support.Envelope

/-! A fixed delayed sequence of structural contrasts, a finite-rank
correction and the observed design yield the two raw singular-value bounds
on the very same family used for minimax risk. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ θ d k : ℕ} [NeZero κ] [NeZero θ] [NeZero k] [NeZero d]
    {X : Type} [MeasurableSpace X] {μ : Measure X} {ξ : Measure (Point d)}
    {D : Order κ k} {E : Order θ d} {β : ℝ} {J₀ : ℕ} {A : CubeL2 k →L[ℝ] CubeL2 d}
    {S : Iso μ (uniformCube k)} {T : Iso ξ (uniformCube d)}
    {old : ProbabilityMeasure (Model.Obs d X) → Prop} {V : Set (Point k)}

omit [NeZero d] in
theorem spline_family (hpair : Paired (brs D) (brs E) A β J₀)
    (ho : ∀ p, old p → Original S T V p)
    (hV : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ V, ε ≤ ‖x‖)
    {h u : ℕ} (g : Detail κ h) (hu : 0 < u) :
    ∃ l : ℕ, ∃ ω ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ v : ℝ, ∀ hv : 0 ≤ v,
      Realization (A.comp ((Detail.contrasts (stages h hu l) g D).damp hv).op) →
      ∃ (ρ : Measure (Point d × Point k)) (_ : IsProbabilityMeasure ρ),
        ρ.map Prod.fst = uniformCube d ∧ ρ.map Prod.snd = uniformCube k ∧
        ∀ {b τ C f L : ℝ} (N : Mixing b τ C f L ω),
        SpectralClass (brs D) (brs E) S T (Subtype.val (p := N.family (T.coupling S ρ) old))
          v c (((stages h hu l).cover κ k : ℝ)^v) := by
  obtain ⟨δ,hδ,H⟩ := Kernel.exists_density D E (J₀-1)
  have hj : J₀ ≤ J₀-1+1 := by omega
  obtain ⟨t,ht,ω,hw,c,hc,ha⟩ := family_singular hpair (Kernel.patch_norm H)
    (fun _ _ hn => Kernel.leading_regular H hδ (hn.trans hj)) ho
  obtain ⟨ε,he,hε⟩ := hV
  obtain ⟨l,hl,hb⟩ := stage_exists (d := k) (ε := ε) h hu (J₀-1+1)
  let s := stages h hu l
  let z := Detail.contrasts s g D
  refine ⟨l,ω,hw,c,hc,?_⟩
  intro v hv P
  let R := Realization.blend ht P (Realization.patch H)
  exact ⟨R.law,R.probability,R.w,R.x,ha s (hj.trans hl) z v hv (Kernel.kill H z hl)
    (off_detail D s g he hε hb) R.law R.w R.x R.inner⟩

end AHT.Common.Support
