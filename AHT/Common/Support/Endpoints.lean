import AHT.Common.Support.Cases
import AHT.Common.Approximation.Cube

/-! Common-class endpoints for general and rectangular supports. The cube
approximation uses the two named analytic inputs. The remaining internal
input consists of the two estimates for the same cube transport. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
open AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ θ m n d : ℕ} [NeZero κ] [NeZero θ] {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u τ f L C C₁ η : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {D : StructuralDomain X} {H : Ball X (flatten m n) hp R}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1} {s : AHT.Smoothness}
    {T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R))}
    {O : Order κ (m+n)} {P : Order θ d}

section
variable (I : Instruments W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (hc : 0 ≤ C₁) (he : Empirical.sieveEntropy
      (design d (ProductPoint m n) (bound hp R) ht) H.classes.restricted C₁ s.q)
    (hs : ∀ j, 1 ≤ j → T j ⊆ H.classes.restricted)
    (hm : ∀ j, 1 ≤ j → Power.PointwiseMeasurable
      ((design d (ProductPoint m n) (bound hp R) ht).score '' T j))
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (hη : 0 ≤ η) (locality : LocalAt Z η)
    (hspline : @Approximation.Sande θ d _ ⟨I.dimension.ne'⟩)
    (hext : Approximation.Rychkov (order I.dimension (hu.trans_le huw)))
    (hpair : ∃ r : ℕ, 0 < r ∧ TransportPairing O P r)

include hf hL hc he hs hm fit hη locality hspline hext hpair

theorem general_support_at :
    ∃ (F : Frame W) (J : Coordinates D), ∃ N U : ℝ,
    ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
        ConclusionAt η F H ht T (hu.trans_le huw) f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) := by
  letI : NeZero d := ⟨I.dimension.ne'⟩
  obtain ⟨F⟩ := Frame.exists_frame I
  obtain ⟨J⟩ := Coordinates.exists_coordinates D
  exact ⟨F,J,full_conclusion_at (combine_indices J F Z hu huw hf hL (SieveData.of_entropy hc he hs hm)
    fit hη locality (Approximation.cubeApprox P _ hspline hext L) hpair)⟩

theorem rectangular_support_at {A : Box (m+n)} {B : Box d}
    (hx : Rectangular X (flatten m n) A) (hy : Rectangular W (idPoint d) B) :
    ∃ (F : Frame W) (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j),
      (∀ j (i : Fin j), ∀ z ∈ X, x j z i = column O i (A.change (Box.unit _) (flatten m n z))) ∧
      (∀ j (i : Fin j), ∀ z ∈ W, b j z i = column P i (B.change (Box.unit _) z)) ∧
      ConclusionAt η F H ht T (hu.trans_le huw) f L C x b := by
  letI : NeZero d := ⟨I.dimension.ne'⟩
  obtain ⟨F,hf',hg⟩ := rectangular_frame I hy
  obtain ⟨J,hj,hi⟩ := rectangular_coordinates D hx
  obtain ⟨_,_,Y,G,hY,hG,h⟩ := full_conclusion_at (combine_indices J F Z hu huw hf hL
    (SieveData.of_entropy hc he hs hm) fit hη locality (Approximation.cubeApprox P _ hspline hext L) hpair)
  exact ⟨F,Y.basis J.chart.toIso,G.basis F.chart.toIso,
    fun j i _ hz => hY.affine hx _ hj hi j i hz,
    fun j i _ hz => hG.affine hy _ hf' hg j i hz,h⟩

end

variable (I : Instruments W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (hc : 0 ≤ C₁) (he : Empirical.sieveEntropy
      (design d (ProductPoint m n) (bound hp R) ht) H.classes.restricted C₁ s.q)
    (hs : ∀ j, 1 ≤ j → T j ⊆ H.classes.restricted)
    (hm : ∀ j, 1 ≤ j → Power.PointwiseMeasurable
      ((design d (ProductPoint m n) (bound hp R) ht).score '' T j))
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (locality : LocalCondition Z s)
    (hspline : @Approximation.Sande θ d _ ⟨I.dimension.ne'⟩)
    (hext : Approximation.Rychkov (order I.dimension (hu.trans_le huw)))
    (hpair : ∃ r : ℕ, 0 < r ∧ TransportPairing O P r)

include hf hL hc he hs hm fit locality hspline hext hpair

theorem general_support :
    ∃ (F : Frame W) (J : Coordinates D), ∃ N U : ℝ,
    ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
        Conclusion F H ht T (hu.trans_le huw) f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) :=
  general_support_at I Z hu huw hf hL hc he hs hm fit s.hq locality hspline hext hpair

theorem rectangular_support {A : Box (m+n)} {B : Box d}
    (hx : Rectangular X (flatten m n) A) (hy : Rectangular W (idPoint d) B) :
    ∃ (F : Frame W) (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j),
      (∀ j (i : Fin j), ∀ z ∈ X, x j z i = column O i (A.change (Box.unit _) (flatten m n z))) ∧
      (∀ j (i : Fin j), ∀ z ∈ W, b j z i = column P i (B.change (Box.unit _) z)) ∧
      Conclusion F H ht T (hu.trans_le huw) f L C x b :=
  rectangular_support_at I Z hu huw hf hL hc he hs hm fit s.hq locality hspline hext hpair hx hy

end AHT.Common.Support
