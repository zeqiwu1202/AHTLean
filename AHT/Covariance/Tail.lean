import AHT.Covariance.Center

/-! Bernstein at the J-dependent threshold used for the four matrix estimates. -/
noncomputable section
open MeasureTheory Real Module
namespace AHT.Covariance

def factor (D : ℝ) := 4 * √D
def radius (n J D : ℝ) := factor D * √(J * log J / n)

theorem factor_pos {D : ℝ} (h : 0 < D) : 0 < factor D := by unfold factor; positivity

theorem radius_pos {n J D : ℝ} (hn : 0 < n) (hj : 1 < J) (hd : 0 < D) :
    0 < radius n J D := by
  have := log_pos hj
  have : 0 < J := by linarith
  exact mul_pos (factor_pos hd) (by positivity)

theorem exponent {n J D : ℝ} (hn : 0 < n) (hj : 1 < J) (hd : 0 < D)
    (h : radius n J D ≤ 1) :
    exp (-((n * radius n J D)^2 / 2) / (n * (D*J) + 2*(D*J)*(n * radius n J D)/3)) ≤
      1 / J^3 := by
  have hp := radius_pos hn hj hd
  have hj' : 0 < J := by linarith
  have hl := log_pos hj
  have he : (n * radius n J D)^2 / 2 = 8 * n * (D*J) * log J := by
    unfold radius factor
    rw [mul_pow,mul_pow,mul_pow, sq_sqrt hd.le, sq_sqrt (by positivity)]
    field_simp; ring
  have hx : n * (D*J) + 2*(D*J)*(n * radius n J D)/3 ≤ 2*n*(D*J) := by
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(D*J)*n),
      (show 0 < n*D*J by positivity)]
  have ht : exp (-(3*log J)) = 1 / J^3 := by
    rw [exp_neg, show 3*log J = log (J^3) by rw [log_pow]; norm_num, exp_log (by positivity), one_div]
  rw [← ht, exp_le_exp, he, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 3*log J),
    (show 0 < n*D*J*log J by positivity)]

variable {Z E F : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] {n : ℕ}

def empirical (X : Z → E) (Y : Z → F) (z : Fin n → Z) :=
  (n : ℝ)⁻¹ • ∑ i, observation X Y (z i)

theorem sum_deviation (μ : Measure Z) (X : Z → E) (Y : Z → F) (z : Fin n → Z)
    (hn : 0 < n) : ∑ i, deviation μ X Y (z i) = (n : ℝ) • (empirical X Y z - cross μ X Y) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [deviation, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, empirical, smul_sub, smul_inv_smul₀ hn', Nat.cast_smul_eq_nsmul]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {μ : Measure Z} [IsProbabilityMeasure μ] {X : Z → E} {Y : Z → F} {D J : ℝ}

theorem White.tail (h : White μ X (D*J)) (g : White μ Y (D*J))
    (tropp : Empirical.MatrixBernstein Z E F) (hn : 0 < n) (hj : 1 < J)
    (hd : 0 < D) (hsize : (finrank ℝ E : ℝ) + finrank ℝ F ≤ D*J)
    (hr : radius n J D ≤ 1) :
    (Empirical.iid μ n).real {z | radius n J D < ‖empirical X Y z - cross μ X Y‖} ≤ D / J^2 := by
  have hj' : 0 < J := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := radius_pos hn' hj hd
  have ht := tropp μ (deviation μ X Y) (2*(D*J)) (D*J) (by positivity) (by positivity)
    (h.center_meas g) (h.center_zero g) (h.center_bound g) (h.variance g) (h.adjoint_variance g)
    n hn (n * radius n J D) (by positivity)
  refine (measureReal_mono ?_).trans (ht.trans ((mul_le_mul hsize
    (exponent hn' hj hd hr) (exp_pos _).le (by positivity)).trans_eq (by field_simp)))
  intro z hz
  simp only [Set.mem_setOf_eq,sum_deviation _ _ _ _ hn,norm_smul,Real.norm_eq_abs,
    abs_of_pos hn']
  exact mul_le_mul_of_nonneg_left (le_of_lt hz) hn'.le

end AHT.Covariance
