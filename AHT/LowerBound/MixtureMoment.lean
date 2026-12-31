import AHT.LowerBound.ProductLikelihood
import AHT.LowerBound.SymmetricPriors
import AHT.LowerBound.Mixture
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Exact second moment for the difference of two finite mixtures,
followed by the matched-moment reduction. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Match

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {U : Z → ℝ}

def signedMoment (ρ η : Measure ℝ) (k : ℕ) : ℝ :=
  (∫ t, t^k ∂ρ) - ∫ t, t^k ∂η

def difference (ρ η : Measure ℝ) (U : Z → ℝ) (n : ℕ) (z : Fin n → Z) : ℝ :=
  (∫ t, ∏ i, (1 + t * U (z i)) ∂ρ) - ∫ t, ∏ i, (1 + t * U (z i)) ∂η

theorem weighted_sum {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {S : Finset ℝ}
    (hρ : ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ)) (f : ℝ → ℝ) :
    (∫ t, f t ∂ρ) = ∑ x : S, ρ.real {x.val} * f x.val := by
  have hs := setIntegral_finset (μ := ρ) (f := f) S IntegrableOn.finset
  rw [Measure.restrict_eq_self_of_ae_mem hρ] at hs
  rw [hs, sum_coe_sort S (fun t => ρ.real {t} * f t)]
  simp only [smul_eq_mul]

theorem difference_sum {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    {S : Finset ℝ} (hρ : ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ)) (hη : ∀ᵐ t ∂η, t ∈ (S : Set ℝ))
    (f : ℝ → ℝ) :
    (∫ t, f t ∂ρ) - ∫ t, f t ∂η =
      ∑ x : S, (ρ.real {x.val} - η.real {x.val}) * f x.val := by
  rw [weighted_sum hρ, weighted_sum hη, ← sum_sub_distrib]
  simp only [sub_mul]

theorem cross (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0) (a b : ℝ) :
    Integrable (fun z => (1+a*U z)*(1+b*U z)) μ ∧
    (∫ z, (1+a*U z)*(1+b*U z) ∂μ) = 1 + a*b*(∫ z, U z^2 ∂μ) := by
  have h₁ : Integrable (fun z => 1 + (a+b)*U z) μ :=
    (integrable_const _).add ((hu.integrable (by norm_num)).const_mul _)
  have h₂ := hu.integrable_sq.const_mul (a*b)
  have he (z : Z) : (1+a*U z)*(1+b*U z) = 1+(a+b)*U z + (a*b)*U z^2 := by ring
  simp only [he]
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_add (integrable_const _)
      ((hu.integrable (by norm_num)).const_mul _), integral_const_mul, integral_const_mul, hm]
  simp

private theorem expand {ι : Type*} [Fintype ι] (p v : ι → ℝ) (σ : ℝ) (n : ℕ) :
    (∑ a, ∑ b, p a * p b * (1 + v a * v b * σ)^n) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * σ^k * (∑ a, p a * v a^k)^2 := by
  have he (a b : ι) : p a * p b * (1 + v a * v b * σ)^n =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * σ^k * (p a * v a^k * (p b * v b^k)) := by
    rw [add_comm 1, add_pow, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [one_pow, mul_pow, mul_pow]
    ring
  simp only [he]
  rw [show (∑ a, ∑ b, ∑ k ∈ range (n+1),
      (n.choose k : ℝ) * σ^k * (p a * v a^k * (p b * v b^k))) =
      ∑ a, ∑ k ∈ range (n+1), ∑ b,
      (n.choose k : ℝ) * σ^k * (p a * v a^k * (p b * v b^k)) from
      sum_congr rfl (fun _ _ => sum_comm), sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [← mul_sum, ← sum_mul, pow_two]

theorem second_moment {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (hη : FiniteOn η (Set.Icc (-1) 1))
    (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0) (n : ℕ) :
    (∫ z, difference ρ η U n z ^ 2 ∂Measure.pi (fun _ : Fin n => μ)) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (∫ z, U z^2 ∂μ)^k * signedMoment ρ η k ^ 2 := by
  classical
  obtain ⟨S, _, hs⟩ := hρ
  obtain ⟨T, _, ht⟩ := hη
  let R := S ∪ T
  have h₁ : ∀ᵐ t ∂ρ, t ∈ (R : Set ℝ) :=
    (show ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ) from ae_iff.mpr hs).mono
      fun _ hx => mem_union_left _ hx
  have h₂ : ∀ᵐ t ∂η, t ∈ (R : Set ℝ) :=
    (show ∀ᵐ t ∂η, t ∈ (T : Set ℝ) from ae_iff.mpr ht).mono
      fun _ hx => mem_union_right _ hx
  let p (x : R) := ρ.real {x.val} - η.real {x.val}
  let L (x : R) (z : Z) := 1 + x.val * U z
  have he (z : Fin n → Z) : difference ρ η U n z = ∑ x : R, p x * ∏ i, L x (z i) :=
    difference_sum h₁ h₂ (fun t => ∏ i, (1+t*U (z i)))
  have hp (k : ℕ) : signedMoment ρ η k = ∑ x : R, p x * x.val^k :=
    difference_sum h₁ h₂ (fun t => t^k)
  simp only [he, hp]
  rw [AHT.mixture_second_moment μ n p L
    (fun a b => (cross hu hm a.val b.val).1)]
  have hl (a b : R) : (∫ z, L a z * L b z ∂μ) =
      1 + a.val * b.val * (∫ z, U z^2 ∂μ) := (cross hu hm _ _).2
  simp only [hl]
  exact expand p (fun x => x.val) _ n

theorem moment_bound {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (k : ℕ) :
    |∫ t, t^k ∂ρ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun t => t^k) (C := 1)
    (hρ.ae_mem.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ht))
  simpa [Real.norm_eq_abs] using h

theorem signed_bound {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (hη : FiniteOn η (Set.Icc (-1) 1)) (k : ℕ) :
    signedMoment ρ η k ^ 2 ≤ 4 := by
  have h : |signedMoment ρ η k| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [moment_bound hρ k, moment_bound hη k])
  nlinarith [sq_abs (signedMoment ρ η k), abs_nonneg (signedMoment ρ η k)]

/-- Remainder of the exponential series after matching the first L moments. -/
def tail (L : ℕ) (x : ℝ) := ∑' k : ℕ, if L < k then x^k / k.factorial else 0

theorem tail_summable (L : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ => if L < k then x^k / k.factorial else (0 : ℝ)) := by
  apply Summable.of_nonneg_of_le _ _ (Real.summable_pow_div_factorial x)
  · intro k
    split <;> positivity
  · intro k
    split
    · exact le_rfl
    · positivity

theorem tail_nonneg (L : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tail L x :=
  tsum_nonneg (fun k => by split <;> positivity)

theorem tail_bound {x : ℝ} {L : ℕ} (hx : 0 ≤ x) (hl : x ≤ (L:ℝ)/(16 * Real.exp 1)) :
    tail L x ≤ 1 / 16^(L+1) := by
  have he := Real.exp_pos 1
  let c := ((16 * Real.exp 1)^(L+1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hp (k : ℕ) (hk : L < k) : x^k ≤ c * (L:ℝ)^k := by
    unfold c
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    calc
      _ ≤ x^k * (16 * Real.exp 1)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]) hk)
          (pow_nonneg hx _)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp hl) _
  calc
    tail L x ≤ ∑' k : ℕ, c * ((L:ℝ)^k / k.factorial) := by
      apply (tail_summable L hx).tsum_le_tsum _ ((Real.summable_pow_div_factorial L).mul_left c)
      intro k
      split
      next hk =>
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hp k hk) (by positivity)
      · positivity
    _ = c * Real.exp L := by rw [tsum_mul_left,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    _ ≤ _ := by
      unfold c
      rw [← div_eq_inv_mul,mul_pow,← Real.exp_nat_mul,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [one_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by push_cast; linarith)

theorem tail_root {x : ℝ} {L : ℕ} (hx : 0 ≤ x) (hl : x ≤ (L:ℝ)/(16 * Real.exp 1)) :
    Real.sqrt (tail L x) ≤ 1 / 4^(L+1) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(tail_bound hx hl).trans_eq ?_⟩
  rw [div_pow,pow_right_comm]
  norm_num

theorem second_series {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (hη : FiniteOn η (Set.Icc (-1) 1))
    (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0) {L n : ℕ} {x : ℝ}
    (hmatch : MatchMoments L ρ η) (hx : (n:ℝ) * (∫ z, U z^2 ∂μ) ≤ x) :
    (∫ z, difference ρ η U n z ^ 2 ∂Measure.pi (fun _ : Fin n => μ)) ≤ 4 * tail L x := by
  rw [second_moment hρ hη hu hm]
  let σ := ∫ z, U z^2 ∂μ
  have hs : 0 ≤ σ := integral_nonneg (fun _ => sq_nonneg _)
  have hx₀ := (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs).trans hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((tail_summable L hx₀).sum_le_tsum
    (range (n+1)) (fun _ _ => by split <;> positivity)) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  split
  next hk =>
    calc
      _ ≤ ((n:ℝ)^k / k.factorial) * σ^k * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n)
          (pow_nonneg hs _)) (signed_bound hρ hη k) (sq_nonneg _) (by positivity)
      _ = 4 * (((n:ℝ)*σ)^k / k.factorial) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx k) (by positivity))
        (by norm_num)
  next hk => simp [signedMoment, hmatch k (le_of_not_gt hk)]

theorem second_small {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (hη : FiniteOn η (Set.Icc (-1) 1))
    (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0) {L n : ℕ}
    (hmatch : MatchMoments L ρ η) (hsize : (n:ℝ) * (∫ z, U z^2 ∂μ) ≤ L/(16 * Real.exp 1)) :
    (∫ z, difference ρ η U n z ^ 2 ∂Measure.pi (fun _ : Fin n => μ)) ≤
      4 / 16^(L+1) := by
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (integral_nonneg (μ := μ) fun z => sq_nonneg (U z))
  refine (second_series hρ hη hu hm hmatch le_rfl).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (tail_bound hp hsize) (by norm_num)

end AHT.LowerBound.Match
