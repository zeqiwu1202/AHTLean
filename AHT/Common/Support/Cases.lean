import AHT.Common.Support.Transport
import AHT.Common.Support.FullClass
import AHT.Common.Support.Entropy

/-! Proposition A.1. The exponent η indexes the local alternatives.
Only s.q enters the entropy assumption. The two need not agree. -/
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

/-- η = d_R / p_R in the lower bound. Zero denotes infinite smoothness. -/
def lowerRateAt (η w : ℝ) :=
  if η = 0 then denseRate w else lowerRate (1/η) w

def minimaxRate (s : AHT.Smoothness) := lowerRateAt s.q s.w

def LocalAt (Z : Primitives D H cD δ₀) (η : ℝ) :=
  0 < η → CaiLow ∧ ∃ r : ℕ, (r:ℝ) ≤ m*(1/η) ∧ Nonempty (Local Z (m*(1/η)) r)

def LocalCondition (Z : Primitives D H cD δ₀) (s : AHT.Smoothness) := LocalAt Z s.q

def ConclusionAt (η : ℝ) (F : Frame W) (H : Ball X (flatten m n) hp R)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R)))
    (hw : 1/2 < s.w) (f L C : ℝ)
    (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j) :=
  ∃ N U : ℝ, 0 ≤ N ∧ 0 ≤ U ∧
    ∀ a : ℝ, 0 ≤ a → 3/4 + a/((m+n:ℕ):ℝ) < s.w →
    ∃ c M Cw : ℝ, 0 < c ∧ c < M ∧ 0 ≤ Cw ∧ ∀ α : ℝ, α < 1 →
      ((design d (ProductPoint m n) (bound hp R) ht).problem H.classes
        (fullClass F x b H.classes ht T (volume.restrict X) hw f L N U C
          (a/((m+n:ℕ):ℝ)) c M Cw)).lowerBound (lowerRateAt η s.w) α

def Conclusion (F : Frame W) (H : Ball X (flatten m n) hp R)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R)))
    (hw : 1/2 < s.w) (f L C : ℝ)
    (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j) :=
  ConclusionAt s.q F H ht T hw f L C x b

theorem combine_indices (J : Coordinates D) (F : Frame W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (data : SieveData d ht H.classes T s C₁)
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (hη : 0 ≤ η) (locality : LocalAt Z η)
    (happrox : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ CubeApprox (brs P) (order F.I.dimension (hu.trans_le huw)) L C₂)
    (hpair : ∃ r : ℕ, 0 < r ∧ TransportPairing O P r) :
    J.common F O P H ht T (hu.trans_le huw) f L C (lowerRateAt η s.w) := by
  letI : NeZero (m+n) := ⟨(Nat.add_pos_left D.dimension n).ne'⟩
  obtain ⟨r,hr,htransport⟩ := hpair
  obtain ⟨G⟩ := htransport.toDesign hr
  obtain ⟨_,hC,ha⟩ := happrox
  unfold lowerRateAt
  split
  · exact J.common_infinite F Z hu huw hf hL data fit hC ha G
  · rename_i h
    obtain ⟨ca,_,hr,⟨A⟩⟩ := locality (lt_of_le_of_ne hη (Ne.symm h))
    exact J.common_finite F Z hu huw hf hL data fit hC ha G A hr ca

theorem combine_cases (J : Coordinates D) (F : Frame W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (data : SieveData d ht H.classes T s C₁)
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (locality : LocalCondition Z s)
    (happrox : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ CubeApprox (brs P) (order F.I.dimension (hu.trans_le huw)) L C₂)
    (hpair : ∃ r : ℕ, 0 < r ∧ TransportPairing O P r) :
    J.common F O P H ht T (hu.trans_le huw) f L C (minimaxRate s) :=
  combine_indices J F Z hu huw hf hL data fit s.hq locality happrox hpair

theorem full_conclusion_at {J : Coordinates D} {F : Frame W} {hw : 1/2 < s.w}
    (h : J.common F O P H ht T hw f L C (lowerRateAt η s.w)) :
    ∃ N U : ℝ, ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
      ConclusionAt η F H ht T hw f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) := by
  obtain ⟨N,U,Y,G,hY,hG,hv⟩ := h
  refine ⟨N,U,Y,G,hY,hG,N,U,Y.nonneg,G.nonneg,?_⟩
  intro a ha hq
  obtain ⟨V⟩ := hv _ (div_nonneg ha (Nat.cast_nonneg _)) hq
  exact V.full

theorem full_conclusion {J : Coordinates D} {F : Frame W} {hw : 1/2 < s.w}
    (h : J.common F O P H ht T hw f L C (minimaxRate s)) :
    ∃ N U : ℝ, ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
      Conclusion F H ht T hw f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) :=
  full_conclusion_at (η := s.q) h

end AHT.Common.Support
