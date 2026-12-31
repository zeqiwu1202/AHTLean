import AHT.Common.Support.Endpoints
import AHT.Common.Walsh.Transport

/-! Proposition A.1. The tree, averaged Markov kernel, corrections, and
approximation on the actual sieves are supplied by the proof. -/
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
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (hη : 0 ≤ η)
    (locality : 0 < η →
      ∃ r : ℕ, (r:ℝ) ≤ m*(1/η) ∧ Nonempty (Local Z (m*(1/η)) r))
    (moments : 0 < η → CaiLow)
    (hspline : @Approximation.Sande θ d _ ⟨I.dimension.ne'⟩)
    (hext : Approximation.Rychkov (order I.dimension (hu.trans_le huw)))


include hf hL hc he hs hm fit hη locality moments hspline hext

theorem minimax_common_class_indices :
    ∃ (F : Frame W) (J : Coordinates D), ∃ N U : ℝ,
    ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
        ConclusionAt η F H ht T (hu.trans_le huw) f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) := by
  letI : NeZero (m+n) := ⟨(Nat.add_pos_left D.dimension n).ne'⟩
  letI : NeZero d := ⟨I.dimension.ne'⟩
  have hloc : LocalAt Z η := fun h => ⟨moments h, locality h⟩
  exact general_support_at I Z hu huw hf hL hc he hs hm fit hη hloc hspline hext
    (Pairing.Walsh.transport_pairing O P)

theorem minimax_rectangles_indices {A : Box (m+n)} {B : Box d}
    (hx : Rectangular X (flatten m n) A) (hy : Rectangular W (idPoint d) B) :
    ∃ (F : Frame W) (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j),
      (∀ j (i : Fin j), ∀ z ∈ X, x j z i = column O i (A.change (Box.unit _) (flatten m n z))) ∧
      (∀ j (i : Fin j), ∀ z ∈ W, b j z i = column P i (B.change (Box.unit _) z)) ∧
      ConclusionAt η F H ht T (hu.trans_le huw) f L C x b := by
  letI : NeZero (m+n) := ⟨(Nat.add_pos_left D.dimension n).ne'⟩
  letI : NeZero d := ⟨I.dimension.ne'⟩
  have hloc : LocalAt Z η := fun h => ⟨moments h, locality h⟩
  exact rectangular_support_at I Z hu huw hf hL hc he hs hm fit hη hloc hspline hext
    (Pairing.Walsh.transport_pairing O P) hx hy

end

variable (I : Instruments W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (hc : 0 ≤ C₁) (he : Empirical.sieveEntropy
      (design d (ProductPoint m n) (bound hp R) ht) H.classes.restricted C₁ s.q)
    (hs : ∀ j, 1 ≤ j → T j ⊆ H.classes.restricted)
    (hm : ∀ j, 1 ≤ j → Power.PointwiseMeasurable
      ((design d (ProductPoint m n) (bound hp R) ht).score '' T j))
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (locality : 0 < s.q →
      ∃ r : ℕ, (r:ℝ) ≤ m*(1/s.q) ∧ Nonempty (Local Z (m*(1/s.q)) r))
    (moments : 0 < s.q → CaiLow)
    (hspline : @Approximation.Sande θ d _ ⟨I.dimension.ne'⟩)
    (hext : Approximation.Rychkov (order I.dimension (hu.trans_le huw)))


include hf hL hc he hs hm fit locality moments hspline hext

theorem minimax_common_class :
    ∃ (F : Frame W) (J : Coordinates D), ∃ N U : ℝ,
    ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
        Conclusion F H ht T (hu.trans_le huw) f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) :=
  minimax_common_class_indices I Z hu huw hf hL hc he hs hm fit s.hq locality moments hspline hext

theorem minimax_rectangles {A : Box (m+n)} {B : Box d}
    (hx : Rectangular X (flatten m n) A) (hy : Rectangular W (idPoint d) B) :
    ∃ (F : Frame W) (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j),
      (∀ j (i : Fin j), ∀ z ∈ X, x j z i = column O i (A.change (Box.unit _) (flatten m n z))) ∧
      (∀ j (i : Fin j), ∀ z ∈ W, b j z i = column P i (B.change (Box.unit _) z)) ∧
      Conclusion F H ht T (hu.trans_le huw) f L C x b :=
  minimax_rectangles_indices I Z hu huw hf hL hc he hs hm fit s.hq locality moments hspline hext hx hy

end AHT.Common.Support
