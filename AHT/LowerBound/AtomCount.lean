import AHT.LowerBound.PriorConcentration

/-! A finite-product Hoeffding bound for the number of inactive cells. -/
noncomputable section
open Finset Function
namespace AHT.LowerBound.Prior

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ} (q : Prior ι) (a : ι)

def hits (a : ι) (θ : Fin J → ι) := univ.filter (fun j => θ j = a)

/-- The two exponents in A.3, before and after using the lower bound on p★. -/
theorem count_tail (hJ : 0 < J) {p : ℝ} (hp : 1/2 ≤ p) (ha : p ≤ q.p a) :
    q.iid (fun θ : Fin J → ι =>
      if ((hits a θ).card:ℝ) < (J:ℝ)/4 then (1:ℝ) else 0) ≤
        Real.exp (-2*J*(p-1/4)^2) ∧
      Real.exp (-2*J*(p-1/4)^2) ≤ Real.exp (-((J:ℝ)/8)) := by
  let g (i : ι) := if i = a then (1:ℝ) else 0
  let r := p-1/4
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hr : 1/4 ≤ r := by unfold r; linarith
  have hg (i) : g i ∈ Set.Icc (0:ℝ) 1 := by unfold g; split <;> simp
  have he : q.expectation g = q.p a := by simp [expectation,g]
  have h (θ : Fin J → ι) :
      (if ((hits a θ).card:ℝ) < (J:ℝ)/4 then (1:ℝ) else 0) ≤ q.tilt g (-r) θ := by
    split_ifs with ht
    case neg => exact (Real.exp_pos _).le
    have hd : q.centeredSum g θ ≤ -(J:ℝ)*r := by
      rw [centeredSum,sum_sub_distrib,he]
      unfold g r
      rw [← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
      unfold hits at ht
      linarith [mul_le_mul_of_nonneg_left ha hj.le]
    have hv : 1 ≤ q.tilt g (-r) θ := by
      apply Real.one_le_exp_iff.mpr
      linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ r by linarith)]
    exact hv
  constructor
  · have ht := q.hoeffding g hg (-r) J
    rw [neg_sq] at ht
    exact (avg_le (p := fun _ => q) h).trans ht
  apply Real.exp_le_exp.mpr
  unfold r at hr
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr 2) hj.le]

theorem miss_bound (hJ : 0 < J) {p : ℝ} (hp : 1/2 ≤ p) (ha : p ≤ q.p a)
    (f : (Fin J → ι) → ℝ) (hf : ∀ θ, 0 ≤ f θ) {b : ℝ} (hb : 0 ≤ b)
    (hgood : ∀ θ, (J:ℝ)/4 ≤ (hits a θ).card → 1 - f θ ≤ b) :
    1 - q.iid f ≤ b + Real.exp (-((J:ℝ)/8)) := by
  have he (θ : Fin J → ι) :
      1 - f θ ≤ b + (if ((hits a θ).card:ℝ) < (J:ℝ)/4 then (1:ℝ) else 0) := by
    split_ifs with ht
    · linarith [hf θ]
    · simpa only [add_zero] using hgood θ (le_of_not_gt ht)
  have hh := avg_le (p := fun _ => q) he
  rw [avg_sub,avg_add,avg_const,avg_const] at hh
  obtain ⟨ht,hp'⟩ := q.count_tail a hJ hp ha
  exact hh.trans (add_le_add le_rfl (ht.trans hp'))

end AHT.LowerBound.Prior
