import AHT.LowerBound.FourierDerivative

/-! A single frequency split proves the fractional-order estimate.
Compare the largest squared coordinate frequency with n². -/
noncomputable section
open MeasureTheory Finset FourierTransform SchwartzMap
open scoped ContDiff Real
namespace AHT.LowerBound.Bump

variable {d k : ℕ} {p n : ℝ} {f : Point d → ℝ}

def weight (p : ℝ) (x : Euclidean d) := (1 + ‖x‖^2)^p
def factor (d : ℕ) (n p : ℝ) := ((d:ℝ)+1)^p * (n^p)^2

theorem factor_nonneg (d : ℕ) (n p : ℝ) : 0 ≤ factor d n p :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

theorem frequency_split (hp : 0 ≤ p) (hk : p ≤ k) (hn : 1 ≤ n)
    {M v : ℝ} (hv : 0 ≤ v)
    (he : v ≤ (d+1:ℝ) * max 1 (M^2)) :
    v^p ≤ factor d n p * (1 + (M^k)^2 / (n^k)^2) := by
  have hnp : 0 < n := by linarith
  have h₁ : 1 ≤ n^2 := one_le_pow₀ hn
  have h₃ : max 1 (M^2) ≤ n^2 * max 1 (M^2/n^2) := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_one,mul_div_cancel₀ _ (by positivity)]
    exact max_le_max h₁ le_rfl
  have h₄ : (max 1 (M^2/n^2))^p ≤ 1 + (M^k)^2 / (n^k)^2 := by
    rcases le_total (M^2/n^2) 1 with h|h
    · rw [max_eq_left h,Real.one_rpow]
      exact le_add_of_nonneg_right (by positivity)
    rw [max_eq_right h]
    refine (Real.rpow_le_rpow_of_exponent_le h hk).trans ?_
    rw [Real.rpow_natCast,div_pow,pow_right_comm,pow_right_comm n]
    exact le_add_of_nonneg_left one_pos.le
  refine (Real.rpow_le_rpow hv
    (he.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) hp).trans ?_
  rw [← mul_assoc,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hnp.le, mul_comm (↑(2:ℕ):ℝ),
    Real.rpow_mul_natCast hnp.le]
  exact mul_le_mul_of_nonneg_left h₄ (by positivity)

theorem largest_frequency (hd : 0 < d) (x : Euclidean d) :
    ∃ i : Fin d, (1 + ‖x‖^2) ≤ (d+1:ℝ) * max 1 ((2*π*‖x.ofLp i‖)^2) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => ‖x.ofLp j‖)
    (show (univ : Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,mem_univ _⟩)
  let M := max 1 ((2*π*‖x.ofLp i‖)^2)
  have h (j : Fin d) : ‖x.ofLp j‖^2 ≤ M := by
    have h₁ : ‖x.ofLp i‖ ≤ 2*π*‖x.ofLp i‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
    exact (pow_le_pow_left₀ (norm_nonneg _) ((hi j (mem_univ _)).trans h₁) 2).trans
      (le_max_right _ _)
  have hh := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← EuclideanSpace.norm_sq_eq] at hh
  refine ⟨i,?_⟩
  change 1 + ‖x‖^2 ≤ (d+1:ℝ)*M
  linarith [show 1 ≤ M from le_max_left _ _]

theorem weighted_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hd : 0 < d) (hp : 0 ≤ p) (hk : p ≤ k) (hn : 1 ≤ n) (x : Euclidean d) :
    weight p x * spectral f x ≤ factor d n p *
      (spectral f x + (∑ i, directional (toSchwartz hf hc) k i x) / (n^k)^2) := by
  obtain ⟨i,hi⟩ := largest_frequency hd x
  have h := frequency_split hp hk hn (by positivity) hi
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ spectral f x from sq_nonneg _)).trans ?_
  rw [mul_assoc,add_mul,one_mul,div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _))) (factor_nonneg _ _ _)
  have he : ((2 * π * ‖x.ofLp i‖)^k)^2 * spectral f x =
      directional (toSchwartz hf hc) k i x := by
    rw [directional,frequency_power,spectral_eq hf hc,← mul_pow]
  rw [he]
  exact single_le_sum (f := fun j => directional (toSchwartz hf hc) k j x)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem weighted_nonneg (f : Point d → ℝ) (p : ℝ) (x : Euclidean d) :
    0 ≤ weight p x * spectral f x :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

theorem weighted_energy (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hd : 0 < d) (hp : 0 ≤ p) (hk : p ≤ k) (hn : 1 ≤ n) :
    Integrable (fun x => weight p x * spectral f x) volume ∧
    ∫ x, weight p x * spectral f x ≤ factor d n p *
      (energy 0 f + d * energy k f / (n^k)^2) := by
  let g := toSchwartz hf hc
  let v := fun x => ∑ i, directional g k i x
  have hv : Integrable v volume := integrable_finsetSum _ (fun i _ => directional_integrable _ _ i)
  have hu := ((spectral_integrable hf hc).add (hv.div_const ((n^k)^2))).const_mul (factor d n p)
  have hm : Measurable (fun x => weight p x * spectral f x) := by
    have hs : Measurable (spectral f) := ((𝓕 g).continuous.norm.pow 2).measurable
    apply Measurable.mul _ hs
    unfold weight
    fun_prop
  have hi : Integrable (fun x => weight p x * spectral f x) volume := by
    apply hu.mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg _ _ _)]
      exact weighted_bound hf hc hd hp hk hn x
  refine ⟨hi,(integral_mono hi hu (weighted_bound hf hc hd hp hk hn)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (spectral_integrable hf hc)
    (hv.div_const _),integral_div,spectral_integral hf hc]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _))) (factor_nonneg _ _ _)
  unfold v
  rw [integral_finsetSum _ (fun i _ => directional_integrable _ _ i)]
  refine (sum_le_sum (s := univ) (fun i _ => direction_energy hf hc k i)).trans_eq ?_
  simp

end AHT.LowerBound.Bump
