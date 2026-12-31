import AHT.Common.Support.Combined
import AHT.Common.Support.Rectangular

/-! Specialize the common-family construction to the primitive
structural assumptions of Theorem 3.1. Pairing and cube approximation
are stated explicitly so the analytic developments can be connected
without further assumptions on the generated laws. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
open AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ θ k d : ℕ} [NeZero κ] [NeZero θ] [NeZero k]

structure PairedDesign (O : Order κ k) (P : Order θ d) where
  β : ℝ
  J₀ : ℕ
  A : CubeL2 k →L[ℝ] CubeL2 d
  pairs : Paired (brs O) (brs P) A β J₀
  h : ℕ
  u : ℕ
  hu : 0 < u
  detail : Detail κ h
  realization : ∀ l v, ∀ hv : 0 ≤ v,
    Nonempty (Realization (A.comp ((Detail.contrasts (stages h hu l) detail O).damp hv).op))

namespace Coordinates

variable {m n r : ℕ} {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u τ f L C C₁ C₂ : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {D : StructuralDomain X} {H : Ball X (flatten m n) hp R}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1} {s : AHT.Smoothness}
    {T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R))}
    {O : Order κ (m+n)} {P : Order θ d}

def common (J : Coordinates D) (F : Frame W) (O : Order κ (m+n)) (P : Order θ d)
    (H : Ball X (flatten m n) hp R) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R)))
    (hw : 1/2 < s.w) (f L C : ℝ) (rate : ℕ → ℝ) :=
  ∃ N U : ℝ, ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
    Columns Y ∧ Columns G ∧ ∀ v : ℝ, 0 ≤ v → 3/4 + v < s.w →
    Nonempty (Verified J.chart.toIso F Y G H.classes ht T (volume.restrict X) hw f L C v rate)

variable [NeZero (m+n)] (J : Coordinates D) (F : Frame W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (data : SieveData d ht H.classes T s C₁)
    (fit : SieveFit (Uniform.law volume X) H.classes T C)
    (hC : 0 ≤ C₂)
    (approx : CubeApprox (brs P) (order F.I.dimension (hu.trans_le huw)) L C₂)
    (G : PairedDesign O P)
include Z hf hL data fit hC approx G

theorem common_infinite :
    J.common F O P H ht T (hu.trans_le huw) f L C (denseRate s.w) := by
  letI : NeZero d := ⟨F.I.dimension.ne'⟩
  letI := Uniform.probability D.positive
  exact combine (positiveBound Z) hf hL data fit (hu.trans_le huw) hC approx
    (J.infinite F Z ht hu huw) (fun _ => J.dense_original F Z ht)
    J.away_from_zero G.pairs G.detail G.hu G.realization

theorem common_finite {p : ℝ} (locality : Local Z (m*p) r) (hr : (r:ℝ) ≤ m*p) (ca : CaiLow) :
    J.common F O P H ht T (hu.trans_le huw) f L C (lowerRate p s.w) := by
  letI : NeZero d := ⟨F.I.dimension.ne'⟩
  letI := Uniform.probability D.positive
  exact combine (positiveBound Z) hf hL data fit (hu.trans_le huw) hC approx
    (J.finite F Z ht hu huw locality hr ca) (fun _ => J.full_original F Z ht)
    J.away_from_zero G.pairs G.detail G.hu G.realization

end Coordinates
end AHT.Common.Support
