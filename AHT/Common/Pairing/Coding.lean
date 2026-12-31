import AHT.Common.Pairing.Route

/-! # Base-q coordinates and the centered monomial signals -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open Address

variable {ι δ : Type} {q κ : ℕ} (e : ι ≃ (δ → Fin q))

def digit (x : Address ι) (d : δ) (n : ℕ) : ℝ :=
  (q:ℝ)⁻¹ ^ n * ((e (x n) d).val:ℝ)

def coding (x : Address ι) (d : δ) := (q:ℝ)⁻¹ * ∑' n, digit e x d n

theorem digit_nonneg (x : Address ι) (d : δ) (n : ℕ) : 0 ≤ digit e x d n := by
  unfold digit; positivity

theorem digit_bound (x : Address ι) (d : δ) (n : ℕ) :
    digit e x d n ≤ (q:ℝ)⁻¹ ^ n * ((q:ℝ)-1) := by
  have h : ((e (x n) d).val:ℝ) + 1 ≤ (q:ℝ) := by exact_mod_cast (e (x n) d).isLt
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr h) (by positivity)

theorem geometric (hq : 1 < q) : Summable (fun n : ℕ => (q:ℝ)⁻¹ ^ n * ((q:ℝ)-1)) :=
  (summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq))).mul_right _

theorem summable_digits (hq : 1 < q) (x : Address ι) (d : δ) :
    Summable (digit e x d) :=
  Summable.of_nonneg_of_le (digit_nonneg _ _ _) (digit_bound _ _ _) (geometric hq)

theorem coding_range (hq : 1 < q) (x : Address ι) (d : δ) :
    coding e x d ∈ Set.Icc (0:ℝ) 1 := by
  have hp : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hu := (summable_digits e hq x d).tsum_le_tsum (digit_bound _ _ _) (geometric hq)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)] at hu
  refine ⟨mul_nonneg (by positivity) (tsum_nonneg (digit_nonneg _ _ _)),?_⟩
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ (q:ℝ)⁻¹ by positivity)).trans_eq
  have ht : 0 < 1 - (q:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hq0 : (q:ℝ) ≠ 0 := (one_pos.trans hp).ne'
  rw [← div_eq_inv_mul,← div_eq_inv_mul,div_eq_iff hq0,div_eq_iff ht.ne',one_mul,mul_sub,mul_one,mul_inv_cancel₀ hq0]

theorem coding_cons (hq : 1 < q) (i : ι) (x : Address ι) :
    coding e (cons (i,x)) = rescale (e i) (coding e x) := by
  funext d
  have he (n : ℕ) : digit e (cons (i,x)) d (n+1) = (q:ℝ)⁻¹ * digit e x d n := by
    rw [digit,digit,pow_succ',mul_assoc]; rfl
  rw [coding,(summable_digits e hq (cons (i,x)) d).tsum_eq_zero_add]
  simp only [he,tsum_mul_left]
  simp only [digit,cons,pow_zero,one_mul,rescale,coding]
  ring

theorem continuous_coding [TopologicalSpace ι] [DiscreteTopology ι] (hq : 1 < q) :
    Continuous (coding e) := by
  refine continuous_pi fun d => continuous_const.mul ?_
  apply continuous_tsum (u := fun n : ℕ => (q:ℝ)⁻¹ ^ n * ((q:ℝ)-1))
  · intro n
    exact continuous_const.mul ((continuous_of_discreteTopology
      (f := fun i : ι => ((e i d).val:ℝ))).comp (continuous_apply n))
  · exact geometric hq
  · intro n x
    rw [Real.norm_eq_abs,abs_of_nonneg (digit_nonneg e x d n)]
    exact digit_bound _ _ _ _

variable [Fintype δ] [DecidableEq δ]

def signal (x : Address ι) (a : Index δ κ) := basis (coding e x) a

omit [DecidableEq δ] in
theorem continuous_signal [TopologicalSpace ι] [DiscreteTopology ι] (hq : 1 < q)
    (a : Index δ κ) : Continuous (fun x => signal e x a) := by
  unfold signal basis
  exact (continuous_finsetProd _ (fun d _ =>
    ((continuous_apply d).comp (continuous_coding e hq)).pow _)).sub continuous_const

theorem signal_cons (hq : 1 < q) (i : ι) (x : Address ι) (a : Index δ κ) :
    signal e (cons (i,x)) a = childMean (e i) a +
      ∑ b, childMatrix (e i) a b * signal e x b := by
  unfold signal
  rw [coding_cons e hq,expansion]

end
end AHT.Common.Pairing.Grid
