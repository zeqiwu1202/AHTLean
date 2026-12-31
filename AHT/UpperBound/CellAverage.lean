import AHT.UpperBound.CellBound
import AHT.UpperBound.PatternAverage
import AHT.UpperBound.WeightSums

/-! Apply the sample selection argument to the signed empirical process.
A weight is zero off its cell. Conditioning on the cell leaves the sign
independent and uniform. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace AHT.Empirical
variable {H X W Z I : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] (D : Design H X W Z)
    (μ : Measure Z) [IsProbabilityMeasure μ]

theorem cond_coin (S : Set Z) :
    cond (μ.prod coin) (S ×ˢ (univ : Set Bool)) = (cond μ S).prod coin := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.prod_smul_left,
    Measure.restrict_prod_eq_prod_univ]

def exponent (q : ℝ) := if 1 < q then q/(q+1) else 1/2

theorem exponent_range (q : ℝ) : exponent q ∈ Ioc (0:ℝ) 1 := by
  unfold exponent
  split
  · next h =>
    have hq : 0 < q := by linarith
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · norm_num

theorem correction_pos (q : ℝ) {n : ℕ} (hn : 0 < n) : 0 < correction q n := by
  unfold correction
  split
  · linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]
  · exact zero_lt_one

theorem scale_le (q : ℝ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    cellScale q m ≤ correction q n * (m:ℝ)^(exponent q) := by
  by_cases h : 1 < q
  · simp [cellScale, correction, exponent, h, ne_of_gt h]
  · simp only [exponent, cellScale, if_neg h, ← Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    unfold correction
    split
    · exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hmn))
    · exact le_rfl

theorem weighted_meas {r : Z → ℝ} (hr : Measurable r) (f : I → H) (i : I) :
    Measurable (weightedScore D r f i) :=
  ((sign_meas.comp measurable_snd).mul (hr.comp measurable_fst)).mul
    ((D.score_meas (f i)).comp measurable_fst)

theorem weighted_bound {r : Z → ℝ} {b : ℝ} (hr : ∀ z, |r z| ≤ b)
    (f : I → H) (i : I) (u : Z × Bool) : |weightedScore D r f i u| ≤ b := by
  rw [weightedScore, abs_mul, abs_mul, abs_sign, one_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (D.score_bound _ _)).trans (hr _)

theorem average_cell [Countable I] [Nonempty I] {r : Z → ℝ} (hr : Measurable r)
    (f : I → H) (j : ℕ) {n : ℕ} (hn : 0 < n) {K q : ℝ} (hk : 0 < K)
    (bound : μ (Dyadic.cell r j) ≠ 0 → ∀ m : ℕ, 0 < m →
      (∫ x, supSum (weightedScore D (Dyadic.weight r j) f) m x
        ∂iid ((cond μ (Dyadic.cell r j)).prod coin) m) ≤ K * cellScale q m) :
    (∫ x, supSum (weightedScore D (Dyadic.weight r j) f) n x ∂iid (μ.prod coin) n)
      ≤ K * correction q n * (n * μ.real (Dyadic.cell r j))^(exponent q) := by
  let S := Dyadic.cell r j ×ˢ (univ : Set Bool)
  have hs : MeasurableSet S := (Dyadic.cell_meas r hr j).prod MeasurableSet.univ
  have hmass : (μ.prod coin).real S = μ.real (Dyadic.cell r j) := by
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl
  rw [← hmass]
  apply Selection.average_power hs (weighted_meas D (Dyadic.weight_meas r hr j) f)
    (weighted_bound D (Dyadic.weight_abs r j) f) _ (exponent_range q).1
      (exponent_range q).2 (mul_pos hk (correction_pos q hn)).le
  · intro hp m hm hmn
    dsimp only [S] at hp ⊢
    rw [Measure.prod_prod, measure_univ, mul_one] at hp
    rw [cond_coin, mul_assoc]
    exact (bound hp m hm).trans (mul_le_mul_of_nonneg_left (scale_le q hm hmn) hk.le)
  · intro i u hu
    have hz : u.1 ∉ Dyadic.cell r j := fun h => hu ⟨h, trivial⟩
    simp [weightedScore, Dyadic.weight, hz]

end AHT.Empirical
