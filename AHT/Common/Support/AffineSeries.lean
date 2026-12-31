import AHT.Common.Support.AffineEnergy

/-! Weighted Fourier bounds for a disjoint sum of profiles expressed
in unit-cube coordinates. Constants use only the fixed box map, the
original shape, and the Sobolev order. -/
noncomputable section
open MeasureTheory Finset AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support.Box
variable {d J : ℕ} {P : Shape d} {p s : ℝ} (R S : Box d) (D : Block P J) (a : Fin J → ℝ)

def term (P : Shape d) (k : ℕ) := R.factor S k * P.energyAt k

theorem term_pos (P : Shape d) (k : ℕ) : 0 ≤ R.term S P k :=
  mul_nonneg (R.factor_nonneg S k) (P.energyAt_nonneg k)

def constant (P : Shape d) (p : ℝ) :=
  R.fourierFactor S p * P.constant p

theorem constant_nonneg (P : Shape d) (p : ℝ) : 0 ≤ R.constant S P p :=
  mul_nonneg (Real.sqrt_nonneg _) (P.constant_nonneg _)

theorem energy_bound (k : ℕ) :
    energy k (D.series a ∘ R.change S) ≤
      (∑ j, (a j)^2)/J * ((D.n:ℝ)^k)^2 * R.term S P k := by
  refine (R.change_energy S (D.series_smooth a) (D.series_compact a) k).trans_eq ?_
  rw [D.series_energy,term]
  ring

theorem fourier_bound (hd : 0 < d) (hp : 0 ≤ p) :
    fourierNorm p (D.series a ∘ R.change S) ≤ R.constant S P p * (D.n:ℝ)^p * rms a := by
  refine (R.change_fourier S hd hp (D.series_smooth a) (D.series_compact a)).trans ?_
  rw [constant,mul_assoc (R.fourierFactor S p) (P.constant p),mul_assoc (R.fourierFactor S p)]
  exact mul_le_mul_of_nonneg_left (D.fourier_bound a hd hp) (Real.sqrt_nonneg _)

theorem scaling (hd : 0 < d) (hs : 0 ≤ s) :
    fourierNorm (d*s) (D.series a ∘ R.change S) ≤ R.constant S P (d*s) * (J:ℝ)^s * rms a := by
  have h := R.fourier_bound S D a hd (mul_nonneg (Nat.cast_nonneg d) hs)
  rwa [D.resolution] at h

end AHT.Common.Support.Box
