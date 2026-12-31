import AHT.UpperBound.Symmetrization

/-! Equation (weighted-threshold-symmetrization) and the expectation
bounds after integrating out the random cell sizes. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace AHT.Empirical
variable {H X W Z I : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] (D : Design H X W Z)
    (μ : Measure Z) [IsProbabilityMeasure μ] [Countable I] [Nonempty I]

def weighted (r : Z → ℝ) (f : I → H) (i : I) (z : Z) := r z * D.score (f i) z

omit [Countable I] [Nonempty I] in
theorem weighted_measurable {r : Z → ℝ} (hm : Measurable r) (f : I → H) (i : I) :
    Measurable (weighted D r f i) := hm.mul (D.score_meas _)

omit [Countable I] [Nonempty I] in
theorem weighted_abs {r : Z → ℝ} {b : ℝ} (hb : ∀ z, |r z| ≤ b) (f : I → H) (i : I) (z : Z) :
    |weighted D r f i z| ≤ b := by
  rw [weighted, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (D.score_bound _ _)).trans (hb z)

theorem split_cells {r : Z → ℝ} {J : ℕ} (hm : Measurable r)
    (hb : ∀ z, |r z| ≤ (2:ℝ)^J) (f : I → H) (n : ℕ) :
    (∫ x, supSum (center μ (weighted D r f)) n x ∂iid μ n) ≤
    2 * ∑ j ∈ Finset.range (J+1), (2:ℝ)^j *
       ∫ u, supSum (weightedScore D (Dyadic.weight r j) f) n u ∂iid (μ.prod coin) n := by
  let g := weighted D r f
  let F := fun j => weightedScore D (Dyadic.weight r j) f
  let R := Finset.range (J+1)
  have he (i : I) (u : Z × Bool) : signed g i u = ∑ j ∈ R, 2^j * F j i u := by
    calc
      _ = sign u.2 * (∑ j ∈ R, 2^j * Dyadic.weight r j u.1) * D.score (f i) u.1 := by
        rw [Dyadic.reconstruct r (hb u.1)]
        exact (mul_assoc _ _ _).symm
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by unfold F weightedScore; ring
  have hp (x : Fin n → Z × Bool) :
      supSum (signed g) n x ≤ ∑ j ∈ R, 2^j * supSum (F j) n x := by
    apply ciSup_le
    intro i
    simp_rw [he]
    rw [Finset.sum_comm]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum, abs_mul, abs_of_pos (show (0:ℝ) < 2^j by positivity)]
    exact mul_le_mul_of_nonneg_left
      (sum_le_supSum (weighted_bound D (Dyadic.weight_abs r j) f) n x i) (by positivity)
  have hg := signed_meas (weighted_measurable D hm f)
  have h₁ := signed_bound (weighted_abs D hb f)
  have hi (j : ℕ) (_ : j ∈ R) :
      Integrable (fun x => (2:ℝ)^j * supSum (F j) n x) (iid (μ.prod coin) n) :=
    (supSum_integrable (weighted_meas D (Dyadic.weight_meas r hm j) f)
      (weighted_bound D (Dyadic.weight_abs r j) f) n _).const_mul _
  have hu := integral_mono (supSum_integrable hg h₁ n _) (integrable_finsetSum _ hi) hp
  rw [integral_finsetSum _ hi] at hu
  simp_rw [integral_const_mul] at hu
  exact (symmetrization μ (weighted_measurable D hm f) (weighted_abs D hb f) n).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))

def sumRate (q n j : ℝ) :=
  if 1 < q then Dyadic.factor (exponent q) * n^(exponent q - 1)
  else √((j+1)*5/n)

theorem cell_sum_bound {q : ℝ} {n : ℕ} (hn : 0 < n)
    {J : ℕ} {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hs : ∑ j ∈ Finset.range (J+1), (4:ℝ)^j * P j ≤ 5) :
    (∑ j ∈ Finset.range (J+1), (2:ℝ)^j * (n * P j)^(exponent q)) / (n:ℝ) ≤
      sumRate q n J := by
  have hp : 0 < (n:ℝ) := by positivity
  unfold sumRate
  split
  · next h =>
    apply Dyadic.rough _ hp hP hs
    rw [exponent, if_pos h, lt_div_iff₀ (by linarith : 0 < q+1)]
    linarith
  · next h =>
    simp_rw [exponent, if_neg h, ← Real.sqrt_eq_rpow]
    exact Dyadic.smooth hp hP hs


theorem weighted_mean {r : Z → ℝ} {J : ℕ} (hm : Measurable r)
    (hb : ∀ z, |r z| ≤ (2:ℝ)^J) (h₂ : MemLp r 2 μ) (hiso : ∫ z, r z ^ 2 ∂μ = 1)
    (f : I → H) {n : ℕ} (hn : 0 < n) {K q : ℝ} (hk : 0 < K)
    (bound : ∀ j, μ (Dyadic.cell r j) ≠ 0 → ∀ m : ℕ, 0 < m →
      (∫ x, supSum (weightedScore D (Dyadic.weight r j) f) m x
        ∂iid ((cond μ (Dyadic.cell r j)).prod coin) m) ≤ K * cellScale q m) :
    (∫ x, supSum (center μ (weighted D r f)) n x ∂iid μ n) / (n:ℝ) ≤
      2 * (K * correction q n) * sumRate q n J := by
  have hu := cell_sum_bound (q := q) hn (fun _ => measureReal_nonneg)
    (Dyadic.mass r μ hm h₂ hiso hb)
  have ht := mul_pos hk (correction_pos q hn)
  apply le_trans (div_le_div_of_nonneg_right (split_cells D μ hm hb f n) (Nat.cast_nonneg n))
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) ht.le))
  rw [← mul_div_assoc, mul_assoc (2:ℝ), Finset.mul_sum _ _ (K * correction q n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm (K*correction q n)]
  exact mul_le_mul_of_nonneg_left (average_cell D μ hm f j hn hk (bound j)) (by positivity)

end AHT.Empirical
