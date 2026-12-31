import AHT.Size.Transfer
import AHT.Size.Coupling

/-! # Restricted fit and the diagonal term in Lemma B.11 -/

open Filter Real MeasureTheory Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace AHT.Size.Restricted

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def empirical (f : Fin n → ℝ) := (∑ i, f i) / n

def stat (x : Fin n → V) (w : ℝ) :=
  Transfer.offDiag x (ContinuousLinearMap.id ℝ V) / w

theorem diagonal (hn : 0 < n) (x : Fin n → V) (w : ℝ) :
    stat x w = (n * ‖Transfer.avg x‖ ^ 2 - empirical (fun i => ‖x i‖ ^ 2)) / w := by
  simp only [stat, Transfer.delete_diag_mean hn, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, empirical]

/-- The normalization w is τ(1−τ)√J. The objective inequality is enough
even if the restricted minimizer is not unique. -/
theorem compare (hn : 0 < n) {x y : Fin n → V} {w : ℝ} (hw : 0 < w)
    (hfit : ‖Transfer.avg x‖ ^ 2 ≤ ‖Transfer.avg y‖ ^ 2) (star : ℝ) :
    stat x w - star ≤ stat y w - star +
      empirical (fun i => ‖y i‖ ^ 2 - ‖x i‖ ^ 2) / w := by
  rw [diagonal hn, diagonal hn]
  unfold empirical
  rw [sum_sub_distrib, sub_div]
  have hk := mul_le_mul_of_nonneg_left hfit (Nat.cast_nonneg (α := ℝ) n)
  have hl := div_le_div_of_nonneg_right hk hw.le
  simp only [sub_div]
  linarith

def Binary (τ x : ℝ) : Prop := x = -τ ∨ x = 1 - τ

theorem square {τ x : ℝ} (hx : Binary τ x) :
    x ^ 2 = (1 - 2 * τ) * x + τ * (1 - τ) := by
  rcases hx with rfl|rfl <;> ring

theorem median {x y : ℝ} (hx : Binary (1/2) x) (hy : Binary (1/2) y) :
    x ^ 2 - y ^ 2 = 0 := by
  rw [square hx, square hy]
  ring

/-- Center each fixed function before substituting the data-dependent fit. -/
theorem centering (z x y : Fin n → ℝ) (τ pop : ℝ)
    (hx : ∀ i, Binary τ (x i)) (hy : ∀ i, Binary τ (y i)) :
    empirical (fun i => z i * (x i ^ 2 - y i ^ 2)) = (1 - 2 * τ) * pop +
      (1 - 2 * τ) * (empirical (fun i => z i * (x i - y i)) - pop) := by
  have h (i : Fin n) : z i * (x i ^ 2 - y i ^ 2) = (1 - 2 * τ) * (z i * (x i - y i)) := by
    rw [square (hx i), square (hy i)]
    ring
  simp only [empirical, h, ← mul_sum]
  ring

theorem split_diagonal (hn : 0 < n) (z zhat x y : Fin n → ℝ) {δ : ℝ}
    (hd : ∀ i, |zhat i - z i| ≤ δ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |empirical (fun i => zhat i * (x i ^ 2 - y i ^ 2))| ≤
      |empirical (fun i => z i * (x i ^ 2 - y i ^ 2))| + δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h (i : Fin n) : |zhat i * (x i ^ 2 - y i ^ 2) - z i * (x i ^ 2 - y i ^ 2)| ≤ δ := by
    rw [← sub_mul, abs_mul]
    have hv : |x i ^ 2 - y i ^ 2| ≤ 1 := by
      have h1 : x i ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx i)]
      have h2 : y i ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hy i)]
      exact abs_le.mpr ⟨by linarith [sq_nonneg (x i)], by linarith [sq_nonneg (y i)]⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (hd i)
  have hle := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => h i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sub_distrib] at hle
  unfold empirical
  rw [abs_div, abs_div, abs_of_pos hn', ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hn']
  exact (abs_sub_abs_le_abs_sub _ _).trans (hle.trans_eq (mul_comm _ _))

/-- Deterministic coefficient bound after passing from empirical to population
moments at the minimizer and the comparator. -/
theorem restricted_moment {Λ : V →L[ℝ] W} {x xhat y yhat : V} {L e : ℝ}
    (hΛ : ‖Λ‖ ≤ L) (hx : ‖x - xhat‖ ≤ e) (hy : ‖yhat - y‖ ≤ e)
    (hfit : ‖Λ xhat‖ ^ 2 ≤ ‖Λ yhat‖ ^ 2) :
    ‖Λ x‖ ≤ L * (‖y‖ + 2 * e) := by
  have hb (v : V) := (Λ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg v))
  have hl := (norm_nonneg _).trans hΛ
  have hx' := (hb (x - xhat)).trans (mul_le_mul_of_nonneg_left hx hl)
  have hy' := (hb (yhat - y)).trans (mul_le_mul_of_nonneg_left hy hl)
  rw [map_sub] at hx' hy'
  have hfit' : ‖Λ xhat‖ ≤ ‖Λ yhat‖ := by nlinarith [norm_nonneg (Λ yhat)]
  linarith only [hx', hy', hfit', hb y, norm_sub_norm_le (Λ x) (Λ xhat),
    norm_sub_norm_le (Λ yhat) (Λ y)]

/-- The rotation of the feasible operator is absorbed into Λ. -/
theorem absorb_bridge {A Λ : V →L[ℝ] W} {x : V} {c d M e : ℝ}
    (hc : 0 < c) (hd : d ≤ c / 2) (hA : ‖A - Λ‖ ≤ d)
    (hB : ‖x‖ ≤ M) (hbridge : c * M ≤ ‖A x‖ + e) :
    M ≤ 2 * (‖Λ x‖ + e) / c := by
  have hM := (norm_nonneg _).trans hB
  have hD := ((A - Λ).le_opNorm x).trans (mul_le_mul hA hB (norm_nonneg _)
    ((norm_nonneg _).trans hA))
  rw [ContinuousLinearMap.sub_apply] at hD
  rw [le_div_iff₀ hc]
  linarith [norm_sub_norm_le (A x) (Λ x), mul_le_mul_of_nonneg_right hd hM]

/-- Positive penalty and optimization error are allowed at order 1/n. -/
theorem compare_slack (hn : 0 < n) {x y : Fin n → V} {w C : ℝ} (hw : 0 < w)
    (hfit : ‖Transfer.avg x‖ ^ 2 ≤ ‖Transfer.avg y‖ ^ 2 + C^2 / n) :
    stat x w ≤ stat y w + empirical (fun i => ‖y i‖ ^ 2 - ‖x i‖ ^ 2) / w + C^2 / w := by
  rw [diagonal hn, diagonal hn]
  unfold empirical
  rw [sum_sub_distrib, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hw.le
  have hi := mul_le_mul_of_nonneg_left hfit (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hi
  rw [sub_div _ _ (n:ℝ)]
  linarith

theorem restricted_slack {Λ : V →L[ℝ] W} {x xhat y yhat : V} {L e C : ℝ}
    (hΛ : ‖Λ‖ ≤ L) (hx : ‖x - xhat‖ ≤ e) (hy : ‖yhat - y‖ ≤ e)
    (hC : 0 ≤ C) (hfit : ‖Λ xhat‖ ^ 2 ≤ ‖Λ yhat‖ ^ 2 + C ^ 2 / n) :
    ‖Λ x‖ ≤ L * (‖y‖ + 2 * e) + C / √(n:ℝ) := by
  have hb (v : V) := (Λ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg v))
  have hl := (norm_nonneg _).trans hΛ
  have hx' := (hb (x - xhat)).trans (mul_le_mul_of_nonneg_left hx hl)
  have hy' := (hb (yhat - y)).trans (mul_le_mul_of_nonneg_left hy hl)
  rw [map_sub] at hx' hy'
  have hd : (C / √(n:ℝ)) ^ 2 = C ^ 2 / n := by rw [div_pow, sq_sqrt (Nat.cast_nonneg _)]
  have he : 0 ≤ C / √(n:ℝ) := by positivity
  have hfit' : ‖Λ xhat‖ ≤ ‖Λ yhat‖ + C / √(n:ℝ) := by
    rw [← hd] at hfit
    nlinarith [norm_nonneg (Λ yhat), mul_nonneg (norm_nonneg (Λ yhat)) he]
  linarith only [hx', hy', hfit', hb y, norm_sub_norm_le (Λ x) (Λ xhat),
    norm_sub_norm_le (Λ yhat) (Λ y)]

end AHT.Size.Restricted
