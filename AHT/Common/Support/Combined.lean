import AHT.Common.Support.SplineFamily
import AHT.Common.Support.Conditions
import AHT.Common.Support.Restricted
import AHT.Common.Support.Columns

/-! Assemble the testing and sieve conclusions for the same family of
laws. The dictionary representatives are chosen before the ill-posedness
exponent. All constants then precede sample size and testing level. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
open AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {X : Type} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X}
    {W : Set (Point d)} {D : Dictionary κ k (CubeL2 k)} {E : Dictionary θ d (CubeL2 d)}
    {N U B τ : ℝ} {s : AHT.Smoothness}

structure Verified (S : Iso μ (uniformCube k)) (F : Frame W)
    (R : Representatives D N) (Y : Representatives E U)
    (K : Classes (Candidates X B)) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (H : ℕ → Set (Candidates X B)) (ξ : Measure X)
    (hw : 1/2 < s.w) (f L C v : ℝ) (rate : ℕ → ℝ) where
  family : ProbabilityMeasure (Model.Obs d X) → Prop
  lower : FamilyBound K ht ξ (volume.restrict W) (F.I.realization hw) f L family rate
  approximation : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ p : Subtype family,
    ∀ j : ℕ, 0 < j → ∀ h : Raw.SquareIntegrable (p.val : Measure (Model.Obs d X))
      (Y.basis F.chart.toIso j ∘ Prod.fst), ∀ φ ∈ K.restricted,
    1/2 * ‖(design d X B ht).moment (p.val : Measure (Model.Obs d X)) φ‖ - Cw * (j:ℝ)^(-s.w) ≤
      ‖(Raw.spanOf h).starProjection ((design d X B ht).moment (p.val : Measure (Model.Obs d X)) φ)‖
  c : ℝ
  M : ℝ
  spectrum : SpectralClass D E S F.chart.toIso (Subtype.val (p := family)) v c M
  raw : ∀ a : Tuning, Raw.Conditions (spectrum.geometry a R Y ht B).data K H s
  restricted : ∀ p : Subtype family,
    K.isNull ((design d X B ht).moment (p.val : Measure (Model.Obs d X))) →
    ∀ j : ℕ, 1 ≤ j →
      sInf ((fun φ => ‖(design d X B ht).moment (p.val : Measure (Model.Obs d X)) φ‖) '' H j)
        ≤ (f*C) * (j:ℝ)^(-(3/4:ℝ))

variable {S : Iso μ (uniformCube k)} {F : Frame W} {K : Classes (Candidates X B)}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1} {H : ℕ → Set (Candidates X B)} {ξ : Measure X}
    {f L C C₁ C₂ β : ℝ} {old : ProbabilityMeasure (Model.Obs d X) → Prop}
    {rate : ℕ → ℝ} {V : Set (Point k)} {J₀ : ℕ} {A : CubeL2 k →L[ℝ] CubeL2 d}
    {O : Order κ k} {P : Order θ d}

theorem combine [IsProbabilityMeasure μ] [NeZero κ] [NeZero θ] [NeZero k] [NeZero d]
    (hB : 0 < B) (hf : 0 < f) (hL : 0 < L) (J : SieveData d ht K H s C₁)
    (hfit : SieveFit μ K H C) (hw : 1/2 < s.w)
    (hC : 0 ≤ C₂) (ha : CubeApprox (brs P) (order F.I.dimension hw) L C₂)
    (risk : F.TwoBounds hw K ht μ ξ old rate)
    (ho : ∀ p, old p → Original S F.chart.toIso V p)
    (hV : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ V, ε ≤ ‖x‖)
    (hpair : Paired (brs O) (brs P) A β J₀)
    {h u : ℕ} (g : Detail κ h) (hu : 0 < u)
    (hA : ∀ l v, ∀ hv : 0 ≤ v,
      Nonempty (Realization (A.comp ((Detail.contrasts (stages h hu l) g O).damp hv).op))) :
    ∃ N U : ℝ, ∃ R : Representatives (brs O) N, ∃ Y : Representatives (brs P) U,
      Columns R ∧ Columns Y ∧ ∀ v : ℝ, 0 ≤ v → 3/4 + v < s.w →
      Nonempty (Verified S F R Y K ht H ξ hw f L C v rate) := by
  obtain ⟨N,R,hR⟩ := columns O
  obtain ⟨U,Y,hY⟩ := columns P
  obtain ⟨l,ω,hw',c,_,hgood⟩ := spline_family hpair ho hV g hu
  obtain ⟨M,hM,hbound⟩ := risk
  let Z := choose hB ht hM hf hL hw'
  refine ⟨N,U,R,Y,hR,hY,?_⟩
  intro v hv hs
  obtain ⟨Q⟩ := hA l v hv
  obtain ⟨ρ,hρ,h₁,h₂,h₃⟩ := hgood v hv Q
  let π := F.chart.toIso.coupling S ρ
  obtain ⟨hb,hcube⟩ := hbound π (F.chart.toIso.snd S h₂) (F.chart.toIso.fst S h₁) Z
  have G := h₃ Z
  let density (p : Subtype (Z.family π old)) :=
    Classical.choice (hb.1 p.val p.property).2.1
  refine ⟨Z.family π old,hb,?_,c,_,G,?_,?_⟩
  · exact ⟨C₂,hC,fun p j hj h _ hφ => projected Y (G.marg p).w (hcube p.val p.property).2 ha hj h hφ⟩
  · exact fun a => G.conditions a R Y J hf hC hs hw density
      (fun p => (hcube p.val p.property).2) ha
  · exact fun p => hfit.null_bound (G.marg p).x hf (density p)

end AHT.Common.Support
