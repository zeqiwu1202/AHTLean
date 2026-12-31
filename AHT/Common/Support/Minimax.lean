import AHT.Common.Support.Coordinates

/-! The concrete structural hypotheses imply the common-family risk
bound and both H^p moment bounds for every admissible tail coupling.
The spline properties are independent of this reduction. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support.Coordinates

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u w s τ : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {D : StructuralDomain X} {H : Ball X (flatten m n) hp R}
    (J : Coordinates D) (F : Frame W) (Z : Primitives D H cD δ₀)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1)

abbrev positiveBound := bound_pos hp (norm_nonneg Z.h |>.trans Z.interior.le)

abbrev denseBaseline :=
  (J.baseline Z).data.baseline (positiveBound Z) ht J.region.wholeRectangle rfl rfl

abbrev localBaseline :=
  (J.baseline Z).data.baseline (positiveBound Z) ht J.region.partialRectangle rfl rfl

def denseFamily (w : ℝ) :=
  letI := Uniform.probability D.positive
  Generated (F.domain J.P') (J.denseBaseline Z ht) u w

def fullFamily (s w : ℝ) :=
  letI := Uniform.probability D.positive
  both (F.domain J.P) (J.localBaseline Z ht) s
    (F.domain J.P') (J.denseBaseline Z ht) u w

variable (hu : 1/2 < u) (huw : u ≤ w)

theorem infinite :
    F.TwoBounds (hu.trans_le huw) H.classes ht (Uniform.law volume X) (volume.restrict X)
      (J.denseFamily F Z ht w) (denseRate w) := by
  letI := Uniform.probability D.positive
  let A := (J.baseline Z).data
  have hk : 0 < m+n := Nat.add_pos_left D.dimension _
  exact F.dense J.P' (hu.trans_le huw) (A.maintained (positiveBound Z) ht J.region.wholeRectangle rfl rfl)
    (J.region.direct (smooth X (flatten m n) hp hk))
    (A.geometry (positiveBound Z) ht J.region.wholeRectangle rfl rfl) (by linarith) huw Uniform.ac

theorem finite (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s) (ca : CaiLow) :
    F.TwoBounds (hu.trans_le huw) H.classes ht (Uniform.law volume X) (volume.restrict X)
      (J.fullFamily F Z ht s w) (lowerRate s w) := by
  letI := Uniform.probability D.positive
  let A := (J.baseline Z).data
  have hk : 0 < m+n := Nat.add_pos_left D.dimension _
  have hm : 0 < (m:ℝ) := by exact_mod_cast D.dimension
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg r).trans hr) hm
  exact F.finite J.P (hu.trans_le huw) J.P'
    (((J.baseline Z).localNull (J.extend Z L)).extension (positiveBound Z) ht)
    (A.geometry (positiveBound Z) ht J.region.partialRectangle rfl rfl)
    (A.maintained (positiveBound Z) ht J.region.wholeRectangle rfl rfl)
    (J.region.direct (smooth X (flatten m n) hp hk))
    (A.geometry (positiveBound Z) ht J.region.wholeRectangle rfl rfl)
    (J.baseline Z).margin hs hr (by linarith) huw Uniform.ac ca

end AHT.Common.Support.Coordinates
