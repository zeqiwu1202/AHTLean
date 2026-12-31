import AHT.LowerBound.DerivativeScaling

/-! A fixed smooth profile placed in disjoint translated cubes.
The side length is r/n and the number of cubes is n^d. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound.Bump

variable {d J : ℕ}

structure Shape (d : ℕ) where
  f : Point d → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  zero : ∀ x, profile x = 0 → f x = 0
  r : ℝ
  pos : 0 < r

structure Block (P : Shape d) (J : ℕ) where
  n : ℕ
  pos : 0 < n
  card : J = n^d
  a : Fin J → Point d
  disjoint : Pairwise (Function.onFun Disjoint (fun j => cell (a j) (P.r / n)))

namespace Shape
def even (r : ℝ) (hr : 0 < r) (d : ℕ) : Shape d :=
  ⟨profile,profile_smooth,profile_compact,fun _ h => h,r,hr⟩

def signed (i : Fin d) (r : ℝ) (hr : 0 < r) : Shape d where
  f := odd i
  smooth := odd_smooth i
  compact := odd_compact i
  zero _ hx := by simp [odd,hx]
  r := r
  pos := hr

def energyAt (P : Shape d) (k : ℕ) := ((P.r⁻¹)^k)^2 * (P.r^d * energy k P.f)

theorem energyAt_nonneg (P : Shape d) (k : ℕ) : 0 ≤ P.energyAt k :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg P.pos.le _) (energy_nonneg _ _))
end Shape

namespace Block
variable {P : Shape d} (D : Block P J) (u : Fin J → ℝ)

def side := P.r / D.n

theorem side_pos : 0 < D.side := div_pos P.pos (by exact_mod_cast D.pos)

def bump (j : Fin J) := dilate P.f (D.a j) D.side (u j)
def series (x : Point d) := ∑ j, D.bump u j x

theorem bump_smooth (j : Fin J) : ContDiff ℝ ∞ (D.bump u j) :=
  dilate_smooth P.smooth _ _ _

theorem series_smooth : ContDiff ℝ ∞ (D.series u) :=
  ContDiff.sum (fun j _ => D.bump_smooth u j)

theorem bump_support (j : Fin J) : tsupport (D.bump u j) ⊆ cell (D.a j) D.side := by
  refine Set.Subset.trans (closure_mono ?_) (local_support (D.a j) D.side_pos)
  intro x hx
  by_contra h
  have he : profile (coord (D.a j) D.side x) = 0 := not_not.mp h
  exact hx (by rw [bump,dilate,P.zero _ he,mul_zero])

theorem bump_compact (j : Fin J) : HasCompactSupport (D.bump u j) := by
  apply HasCompactSupport.intro
    (isCompact_Icc (a := D.a j) (b := fun i => D.a j i + D.side))
  intro x hx
  by_contra h
  have he := D.bump_support u j (subset_tsupport _ h)
  exact hx ⟨fun i => (he i trivial).1.le,fun i => (he i trivial).2.le⟩

theorem series_compact : HasCompactSupport (D.series u) := by
  apply HasCompactSupport.intro (isCompact_iUnion (D.bump_compact u))
  intro x hx
  apply sum_eq_zero
  intro j _
  by_contra h
  exact hx (Set.mem_iUnion.mpr ⟨j,subset_tsupport _ h⟩)

theorem bump_energy (k : ℕ) (j : Fin J) :
    energy k (D.bump u j) = (u j)^2 / J * ((D.n:ℝ)^k)^2 * P.energyAt k := by
  have hn : 0 < (D.n:ℝ) := by exact_mod_cast D.pos
  have hr := P.pos
  have hj : (J:ℝ) = (D.n:ℝ)^d := by exact_mod_cast D.card
  rw [bump,energy_dilate P.smooth D.side_pos,side,Shape.energyAt,hj,inv_div]
  simp only [div_pow,inv_pow]
  field_simp

theorem series_energy (k : ℕ) :
    energy k (D.series u) = (∑ j, (u j)^2) / J * ((D.n:ℝ)^k)^2 * P.energyAt k := by
  unfold series
  rw [energy_sum (D.bump_smooth u) (D.bump_compact u) (D.bump_support u) D.disjoint]
  simp only [D.bump_energy,← sum_mul,← sum_div]

theorem series_bound (k : ℕ) {C z : ℝ}
    (hC : ∀ x, derivativeSize k P.f x ≤ C) (hz : ∀ j, |u j| ≤ z) (x : Point d) :
    derivativeSize k (D.series u) x ≤ z * (D.n:ℝ)^k * ((P.r⁻¹)^k * C) := by
  have hj : 0 < J := D.card.symm ▸ pow_pos D.pos _
  have hp := D.side_pos
  have hr := P.pos
  have hu : 0 ≤ z := (abs_nonneg _).trans (hz ⟨0,hj⟩)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  unfold series
  rw [derivative_sum_size (D.bump_smooth u) (D.bump_support u) D.disjoint]
  by_cases h : ∃ i, x ∈ cell (D.a i) D.side
  · obtain ⟨i,hi⟩ := h
    have hn (j : Fin J) (hj : j ≠ i) :=
      derivative_outside (D.bump_support u) (show x ∉ cell (D.a j) D.side from
        fun hx => Set.disjoint_left.mp (D.disjoint hj) hx hi) k
    rw [sum_eq_single i (fun j _ hj => by rw [derivativeSize,hn j hj,norm_zero]) (by simp),
      bump,derivative_dilate P.smooth hp]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hz i) (by positivity))
      (hC _) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [side,inv_div,div_eq_mul_inv,mul_pow]
    ring
  push Not at h
  simp only [derivativeSize,derivative_outside (D.bump_support u) (h _) k,norm_zero,sum_const_zero]
  positivity

end Block
end AHT.LowerBound.Bump
