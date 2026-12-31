import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import AHT.LowerBound.ProductPrior

/-! Concentration of averages under a discrete product prior. -/
noncomputable section
open Finset Function MeasureTheory
namespace AHT.LowerBound.Prior
variable {ι : Type*} [Fintype ι] {J : ℕ} (q : Prior ι) (f : ι → ℝ)

def expectation := ∑ t, q.p t * f t

def centeredSum (θ : Fin J → ι) := ∑ j, (f (θ j) - q.expectation f)

theorem cross_zero (j k : Fin J) (h : j ≠ k) :
    q.iid (fun θ => (f (θ j) - q.expectation f) * (f (θ k) - q.expectation f)) = 0 := by
  let p : Fin J → Prior ι := fun _ => q
  have hr := resample p j q
    (fun θ => (f (θ j) - q.expectation f) * (f (θ k) - q.expectation f))
  have he : update p j q = p := update_eq_self j p
  rw [he] at hr
  change avg p _ = _
  rw [← hr]
  have hz : (∑ t, q.p t * (f t - q.expectation f)) = 0 := by
    simp [mul_sub, sum_sub_distrib, ← sum_mul, q.total,expectation]
  simp only [update_self, update_of_ne h.symm, ← mul_assoc, ← sum_mul, hz,
    zero_mul, avg_const]

theorem expectation_mem (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) :
    q.expectation f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg (fun t _ => mul_nonneg (q.nonneg t) (hf t).1),
    (sum_le_sum fun t _ => mul_le_of_le_one_right (q.nonneg t) (hf t).2).trans_eq q.total⟩

theorem second_bound (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (J : ℕ) :
    q.iid (fun θ : Fin J → ι => (q.centeredSum f θ)^2) ≤ J := by
  simp only [iid, centeredSum, pow_two, sum_mul, mul_sum, avg_sum]
  have he (j : Fin J) : (∑ k, avg (fun _ => q) (fun θ =>
      (f (θ j) - q.expectation f) * (f (θ k) - q.expectation f))) ≤ 1 := by
    change (∑ k, q.iid (fun θ =>
      (f (θ j) - q.expectation f) * (f (θ k) - q.expectation f))) ≤ 1
    rw [sum_eq_single_of_mem j (mem_univ j) (fun k _ hkj => q.cross_zero f j k hkj.symm)]
    apply le_trans (avg_le (g := fun _ => 1) _)
    · exact (avg_const _ _).le
    intro θ
    rw [← pow_two, ← sq_abs]
    apply pow_le_one₀ (abs_nonneg _)
    rw [abs_le]
    obtain ⟨ha,hb⟩ := hf (θ j)
    obtain ⟨hc,hd⟩ := q.expectation_mem f hf
    constructor <;> linarith
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) (fun j _ => he j))
  simp

open Real ProbabilityTheory

/-- Hoeffding's lemma on the actual discrete prior. -/
theorem single_mgf (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (u : ℝ) :
    ∑ i, q.p i * exp (u * (f i - q.expectation f)) ≤ exp (u^2 / 8) := by
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let p := PMF.ofFintype (fun i => ENNReal.ofReal (q.p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => q.nonneg i),q.total,ENNReal.ofReal_one])
  have he (g : ι → ℝ) : (∫ i, g i ∂p.toMeasure) = q.expectation g := by
    rw [integral_fintype Integrable.of_finite,expectation]
    refine sum_congr rfl fun i _ => ?_
    rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    exact congrArg (· * g i) (ENNReal.toReal_ofReal (q.nonneg i))
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) (X := f)
    (Measurable.of_discrete.aemeasurable) (.of_forall hf)).mgf_le u
  rw [mgf,he f,he] at h
  refine h.trans_eq ?_
  congr 1
  norm_num
  ring

def tilt (r : ℝ) (θ : Fin J → ι) :=
  exp (4*r*q.centeredSum f θ - 4*J*r^2)

theorem hoeffding (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (r : ℝ) (J : ℕ) :
    q.iid (q.tilt (J := J) f r) ≤ exp (-2*J*r^2) := by
  let u := 4*r
  let m i := q.p i * exp (u*(f i-q.expectation f))
  have he : q.iid (q.tilt (J := J) f r) =
      (∑ i, m i)^J / exp (4*J*r^2) := by
    rw [iid,avg]
    simp only [tilt,exp_sub,← mul_div_assoc,← sum_div,centeredSum,
      mul_sum,Real.exp_sum,weight,←prod_mul_distrib]
    have eq := Fintype.prod_sum (κ := fun _ : Fin J => ι) (fun _ i => m i)
    simp only [prod_const,card_univ,Fintype.card_fin] at eq
    rw [eq]
  rw [he]
  have hp : 0 ≤ ∑ i, m i := sum_nonneg fun i _ => mul_nonneg (q.nonneg i) (exp_pos _).le
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp (q.single_mgf f hf u) J)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_sub]
  unfold u
  ring_nf

/-- Probability of the complement of the good event in A.5, under either prior. -/
theorem average_tail (hJ : 0 < J) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 < r) :
    q.iid (fun θ : Fin J → ι =>
      if r < |(∑ j, f (θ j)) / J - q.expectation f| then (1:ℝ) else 0) ≤
        2 * exp (-2*J*r^2) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have ha (θ : Fin J → ι) :
      (if r < |(∑ j, f (θ j)) / J - q.expectation f| then (1:ℝ) else 0) ≤
        q.tilt f r θ + q.tilt f (-r) θ := by
    have hp : 0 < q.tilt f r θ := exp_pos _
    have hn : 0 < q.tilt f (-r) θ := exp_pos _
    split_ifs with ht
    case neg => exact (add_pos hp hn).le
    have he : (∑ j, f (θ j)) / J - q.expectation f = q.centeredSum f θ / J := by
      rw [centeredSum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hj.ne']
    rw [he,abs_div,abs_of_pos hj,lt_div_iff₀ hj,lt_abs] at ht
    rcases ht with ht|ht
    · have hu : 1 ≤ q.tilt f r θ := one_le_exp_iff.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left ht.le hr.le])
      linarith
    have hu : 1 ≤ q.tilt f (-r) θ := one_le_exp_iff.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left ht.le hr.le])
    linarith
  have he := avg_le (p := fun _ => q) ha
  rw [avg_add] at he
  have hneg := q.hoeffding f hf (-r) J
  rw [neg_sq] at hneg
  rw [two_mul]
  exact he.trans (add_le_add (q.hoeffding f hf r J) hneg)

theorem average_bound (hJ : 0 < J) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1)
    {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (g : (Fin J → ι) → ℝ) (hg : ∀ θ, g θ ≤ 1)
    (h : ∀ θ, |(∑ j, f (θ j)) / J - q.expectation f| ≤ r → g θ ≤ b) :
    q.iid g ≤ b + 2 * exp (-2*J*r^2) := by
  have he (θ : Fin J → ι) :
      g θ ≤ b + (if r < |(∑ j, f (θ j)) / J - q.expectation f| then (1:ℝ) else 0) := by
    split_ifs with ht
    · exact (hg θ).trans (le_add_of_nonneg_left hb)
    · simpa only [add_zero] using h θ (le_of_not_gt ht)
  have hh := avg_le (p := fun _ => q) he
  rw [avg_add, avg_const] at hh
  exact hh.trans (add_le_add le_rfl (q.average_tail f hJ hf hr))

end AHT.LowerBound.Prior
