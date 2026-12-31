import AHT.Common.Support.CubeSpace

/-! A single bound for represented profiles at every resolution. -/
noncomputable section
open MeasureTheory Finset AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support
variable {d J : ℕ} {W : Set (Point d)} {w : ℝ}
    {R S : Box d} (T : Tiling W J)

namespace Bounds
variable (Y : Window W) (R S : Box d) (w : ℝ)

def even := S.constant R (Shape.even Y.s Y.pos d) (d*w)
def odd := S.constant R (Shape.signed Y.i Y.s Y.pos) (d*w) * √(volume.real W/Y.s^d)
def aux := fourierNorm (d*w) (localOdd Y.i Y.b Y.s (volume.real W) ∘ S.change R)

def all := max (max 0 (fourierNorm (d*w) (cutoff d 1)))
  (max (even Y R S w) (max (odd Y R S w) (aux Y R S w)))

theorem pos : 0 ≤ all Y R S w := (le_max_left _ _).trans (le_max_left _ _)
theorem fixed_le : fourierNorm (d*w) (cutoff d 1) ≤ all Y R S w :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem even_le : even Y R S w ≤ all Y R S w := (le_max_left _ _).trans (le_max_right _ _)
theorem odd_le : odd Y R S w ≤ all Y R S w :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem aux_le : aux Y R S w ≤ all Y R S w :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

end Bounds

theorem even_zero (hT : Located T.toWindow R) (a : Fin J → ℝ) (x : Point d)
    (hx : x ∉ R.region) : T.evenBlock.series a x = 0 := by
  apply sum_eq_zero
  intro j _
  by_contra h
  exact hx (hT.first (T.within j (T.evenBlock.bump_support a j (subset_tsupport _ h))))

theorem signed_zero (hT : Located T.toWindow R) (a : Fin J → ℝ) (x : Point d)
    (hx : x ∉ R.region) : T.signedBlock.series a x = 0 := by
  apply sum_eq_zero
  intro j _
  by_contra h
  exact hx (hT.first (T.within j (T.signedBlock.bump_support a j (subset_tsupport _ h))))

theorem cube_profiles (hW : 0 < volume.real W) (hT : Located T.toWindow R)
    (U : Chart W (idPoint d) R S) (hp : (d:ℝ) < 2*(d*w)) (hw : 0 ≤ w) :
    LocalProfiles (T.grid hW (Set.Subset.refl W)) (U.target hp) w
      (Bounds.all T.toWindow R S w) := by
  have hd : 0 < d := Nat.zero_lt_of_lt T.i.isLt
  refine ⟨⟨Bounds.pos _ _ _ _,(U.fixed hp hd).mono (Bounds.fixed_le _ _ _ _),?_⟩,?_,?_⟩
  · have hz (x : Point d) (hx : x ∉ R.region) : localOdd T.i T.b T.s (volume.real W) x = 0 := by
      by_contra h
      exact hx (hT.second (localOdd_support _ _ T.pos _ (subset_tsupport _ h)))
    exact (U.represent hp hd (localOdd_smooth _ _ _ _) (localOdd_compact _ _ T.pos _) hz).mono
      (Bounds.aux_le T.toWindow R S w)
  · intro a z hz
    have hz' : 0 ≤ z := (abs_nonneg _).trans (hz ⟨0,T.count⟩)
    rw [← T.even_eq hW]
    refine (U.represent hp hd (T.evenBlock.series_smooth a)
      (T.evenBlock.series_compact a) (even_zero T hT a)).mono ?_
    exact (S.scaling R T.evenBlock a hd hw).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (Bounds.even_le T.toWindow R S w)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (rms_le hz' hz)
      (Real.sqrt_nonneg _) (mul_nonneg (Bounds.pos _ _ _ _) (by positivity)))
  intro a
  rw [← T.signed_eq hW]
  let u := T.signedWeights (volume.real W) a
  refine (U.represent hp hd (T.signedBlock.series_smooth u)
    (T.signedBlock.series_compact u) (signed_zero T hT u)).mono
      ((S.scaling R T.signedBlock u hd hw).trans ?_)
  unfold u
  rw [T.normalized hW]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Bounds.odd_le T.toWindow R S w) (Real.rpow_nonneg (Nat.cast_nonneg J) w))
    (Real.sqrt_nonneg _))
  unfold Bounds.odd
  ring

end AHT.Common.Support
