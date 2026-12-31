import AHT.LowerBound.Response
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Separation in an arbitrary real inner product space. In the application,
the space is L² of the instrument law and the vector one represents constants. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Separation

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The index none labels the fixed auxiliary odd profile. -/
structure Profiles (J : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  one : E
  b : Fin J → E
  u : Option (Fin J) → E
  orthonormal : Orthonormal ℝ u
  mean : ∀ i, inner ℝ (u i) one = 0
  cross : ∀ i j, inner ℝ (u i) (b j) = 0

structure Coeff (J : ℕ) where
  a : Fin J → ℝ
  offset : ℝ
  cap : ℝ
  rem : ℝ

def oddCoeff (q : Coeff J) (c ν : ℝ) : Option (Fin J) → ℝ
  | none => c * q.rem
  | some j => c * ν / √J * (J * q.a j + q.cap)

def expansion (P : Profiles J E) (q : Coeff J) (c ν : ℝ) : E :=
  ((∑ j, q.a j) + q.offset) • P.one +
    ∑ j, (ν / 2 * (J * q.a j - ∑ k, q.a k)) • P.b j +
    ∑ i, oddCoeff q c ν i • P.u i

theorem projected (P : Profiles J E) (q : Coeff J) (c ν : ℝ) (i : Option (Fin J)) :
    inner ℝ (P.u i) (expansion P q c ν) = oddCoeff q c ν i := by
  rw [expansion, inner_add_right, P.orthonormal.inner_right_fintype]
  simp [inner_add_right, inner_smul_right, inner_sum, P.mean, P.cross]

theorem cap_add_rem (t M y : ℝ) :
    Response.cap t M y + Response.excess t M y = |y-t| := by
  unfold Response.cap Response.excess
  rcases le_total |y-t| M with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  ring

theorem cap_add_rem_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {t y : X → ℝ} {M D : ℝ}
    (hc : Integrable (fun x => Response.cap (t x) M (y x)) μ)
    (hr : Integrable (fun x => Response.excess (t x) M (y x)) μ)
    (hg : D ≤ ∫ x, |y x - t x| ∂μ) :
    D ≤ (∫ x, Response.cap (t x) M (y x) ∂μ) +
      ∫ x, Response.excess (t x) M (y x) ∂μ := by
  rw [← integral_add hc hr]
  simp only [cap_add_rem]
  exact hg

variable {c ν D : ℝ} {q h : Coeff J}

theorem bessel (P : Profiles J E) (q h : Coeff J) (c ν : ℝ) :
    (c * q.rem - c * h.rem)^2 +
    ∑ j, (oddCoeff q c ν (some j) - oddCoeff h c ν (some j))^2 ≤
      ‖expansion P q c ν - expansion P h c ν‖^2 := by
  have hb := P.orthonormal.sum_inner_products_le (s := univ)
    (expansion P q c ν - expansion P h c ν)
  rw [Fintype.sum_option] at hb
  simp only [inner_sub_right, projected, Real.norm_eq_abs, sq_abs] at hb
  exact hb

theorem quarter_bound (hJ : 0 < J) (hc : 0 ≤ c) (hν : 0 ≤ ν)
    (ha : ∀ j, 0 ≤ q.a j) (hq : 0 ≤ q.cap) (hh : h.cap = 0)
    (S : Finset (Fin J)) (hs : (J:ℝ)/4 ≤ S.card) (hz : ∀ j ∈ S, h.a j = 0) :
    c^2 * (ν^2/4) * q.cap^2 ≤
      ∑ j, (oddCoeff q c ν (some j) - oddCoeff h c ν (some j))^2 := by
  have hp : 0 < (J : ℝ) := by exact_mod_cast hJ
  let r := c*ν / √J * q.cap
  have hr : 0 ≤ r := by unfold r; positivity
  have he : c^2 * (ν^2/4) * q.cap^2 = ((J:ℝ)/4) * r^2 := by
    unfold r
    rw [mul_pow, div_pow, Real.sq_sqrt hp.le]
    field_simp
  rw [he]
  calc
    _ ≤ (S.card : ℝ) * r^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = ∑ _j ∈ S, r^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ S, (oddCoeff q c ν (some j) - oddCoeff h c ν (some j))^2 := by
      apply sum_le_sum
      intro j hj
      apply pow_le_pow_left₀ hr _ 2
      simp only [oddCoeff, hz j hj, hh, mul_zero, add_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hp.le (ha j))) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem split_bound (hν : 0 ≤ ν) (hν' : ν ≤ 1) (hD : 0 ≤ D)
    {a b : ℝ} (hg : D ≤ a + b) :
    c^2 * ν^2 / 8 * D^2 ≤ (c*b)^2 + c^2 * (ν^2/4) * a^2 := by
  have hh := pow_le_pow_left₀ hD hg 2
  have he := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ c^2 * ν^2 / 8)
  have hv := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hν hν')
    (by positivity : 0 ≤ c^2*b^2)
  have hn := mul_nonneg (sq_nonneg (c*ν)) (sq_nonneg (a-b))
  linarith [mul_nonneg (sq_nonneg c) (sq_nonneg b)]

theorem separation (P : Profiles J E) (hJ : 0 < J) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1) (hD : 0 ≤ D) (hg : D ≤ q.cap + q.rem)
    (ha : ∀ j, 0 ≤ q.a j) (hq : 0 ≤ q.cap) (hh : h.cap = 0) (hr : h.rem = 0)
    (S : Finset (Fin J)) (hs : (J:ℝ)/4 ≤ S.card) (hz : ∀ j ∈ S, h.a j = 0) :
    c * ν * D / √8 ≤ ‖expansion P q c ν - expansion P h c ν‖ := by
  have hb := bessel P q h c ν
  rw [hr, mul_zero, sub_zero] at hb
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have h₁ := quarter_bound hJ hc hν ha hq hh S hs hz
  have h₂ := split_bound (c := c) hν hν' hD hg
  linarith

/-- Separation after rescaling by the CDF coefficient and taking an infimum
over the entire nonempty restricted class. -/
theorem class_distance {I : Type*} [Nonempty I] (P : Profiles J E) (q : I → Coeff J)
    (hJ : 0 < J) (hc : 0 ≤ c) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    {δ Δ cD cτ V : ℝ} (hτ : 0 < cτ) (hV : 0 < V) (hD : 0 ≤ cD * Δ * δ)
    (hg : ∀ i, cD * Δ * δ ≤ (q i).cap + (q i).rem)
    (ha : ∀ i j, 0 ≤ (q i).a j) (hq : ∀ i, 0 ≤ (q i).cap)
    (hh : h.cap = 0) (hr : h.rem = 0)
    (S : Finset (Fin J)) (hs : (J:ℝ)/4 ≤ S.card) (hz : ∀ j ∈ S, h.a j = 0) :
    cτ * c * cD / (V * √8) * ν * Δ * δ ≤
      ⨅ i, ‖(cτ/V) • (expansion P (q i) c ν - expansion P h c ν)‖ := by
  apply le_ciInf
  intro i
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hτ hV)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (separation P hJ hc hν hν' hD (hg i) (ha i) (hq i) hh hr S hs hz) (div_pos hτ hV).le)
  ring

end AHT.LowerBound.Separation
