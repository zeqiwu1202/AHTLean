import AHT.Size.Rejection
import Mathlib.Probability.IdentDistribIndep

/-! # Bernoulli coupling and transport to the oracle statistic in Lemma B.11 -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace AHT.Size.Coupling

/-- Probability of the auxiliary success given a success at the comparator. -/
def afterSuccess (p τ : ℝ) := min p τ / p

/-- Probability of the auxiliary success given a failure at the comparator. -/
def afterFailure (p τ : ℝ) := (τ - min p τ) / (1 - p)

/-- The conditional Bernoulli kernel obtained by thresholding the two
uniform draws. Zero-probability rows are allowed. -/
theorem kernel {p τ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    afterSuccess p τ ∈ Icc (0 : ℝ) 1 ∧ afterFailure p τ ∈ Icc (0 : ℝ) 1 ∧
    p * afterSuccess p τ = min p τ ∧ (1 - p) * afterFailure p τ = τ - min p τ := by
  have hm := le_min hp.1 hτ.1
  have hd : 0 ≤ τ - min p τ := sub_nonneg.mpr (min_le_right _ _)
  have hu : τ - min p τ ≤ 1 - p := by
    rcases le_total p τ with h|h
    · rw [min_eq_left h]
      linarith [hτ.2]
    · rw [min_eq_right h, sub_self]
      exact sub_nonneg.mpr hp.2
  have hfrac (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      a / b ∈ Icc (0 : ℝ) 1 ∧ b * (a / b) = a := by
    rcases (ha.trans hab).eq_or_lt with h|h
    · have ha0 : a = 0 := by linarith
      simp [ha0]
    · exact ⟨⟨div_nonneg ha h.le, (div_le_iff₀ h).mpr (by linarith)⟩, mul_div_cancel₀ _ h.ne'⟩
  obtain ⟨h1, e1⟩ := hfrac _ _ hm (min_le_left p τ)
  obtain ⟨h0, e0⟩ := hfrac _ _ hd hu
  exact ⟨h1, h0, e1, e0⟩

theorem marginal {p τ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    p * afterSuccess p τ + (1 - p) * afterFailure p τ = τ := by
  obtain ⟨_, _, e1, e0⟩ := kernel hp hτ
  rw [e1, e0]
  ring

/-- Conditional mean squared difference equals the probability of a mismatch. -/
theorem mismatch {p τ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    p * (1 - afterSuccess p τ) + (1 - p) * afterFailure p τ = |p - τ| := by
  obtain ⟨_, _, e1, e0⟩ := kernel hp hτ
  rw [mul_sub, e1, e0]
  rcases le_total p τ with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Direct calculation on the uniform latent variable. The integrand
vanishes outside (0,1] when both thresholds belong to [0,1]. -/
theorem mismatch_integral (p τ : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ τ) :
    (∫ u : ℝ, (((Ioc (0 : ℝ) p).indicator (fun _ => (1 : ℝ)) u - τ) -
      ((Ioc (0 : ℝ) τ).indicator (fun _ => (1 : ℝ)) u - τ)) ^ 2) = |p - τ| := by
  have hd (u : ℝ) : (((Ioc (0 : ℝ) p).indicator (fun _ => (1 : ℝ)) u - τ) -
      ((Ioc (0 : ℝ) τ).indicator (fun _ => (1 : ℝ)) u - τ)) ^ 2 =
      (Ioc (min p τ) (max p τ)).indicator (fun _ => (1 : ℝ)) u := by
    simp only [indicator, mem_Ioc, min_lt_iff, le_max_iff]
    split_ifs <;> grind
  simp_rw [hd]
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
    smul_eq_mul, mul_one, max_eq_left (sub_nonneg.mpr min_le_max)]
  rcases le_total p τ with h|h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

theorem residual_product {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    (a * b - c * d) ^ 2 ≤ 2 * ((a - c) ^ 2 + (b - d) ^ 2) := by
  have hs (x y : ℝ) (hy : |y| ≤ 1) : (x * y) ^ 2 ≤ x ^ 2 := by
    have h : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    rw [mul_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (sq_nonneg x)
  have h1 := hs (a - c) b hb
  have h2 := hs (b - d) c hc
  have h3 := sq_nonneg ((a - c) * b - (b - d) * c)
  linarith only [h1, h2, h3]

/-- Apply the same measurable oracle formula to both independent samples
of pairs (W, residual). Joint equality across the grid is unnecessary. -/
theorem transport {E : Experiment} {G : Grid} {n : ℕ} {V : Type*} [MeasurableSpace V]
    {X Y : Fin n → E.Ω → V} (hind : iIndepFun X E.P) (hind' : iIndepFun Y E.P)
    (h : ∀ i, IdentDistrib (X i) (Y i) E.P E.P)
    (f : ℕ → (Fin n → V) → ℝ) (hf : ∀ i ∈ G.slots n, Measurable (f i))
    (hX : ∀ i ∈ G.slots n, E.star i = fun ω => f i (fun j => X j ω))
    (hY : ∀ i ∈ G.slots n, E.oracle i = fun ω => f i (fun j => Y j ω)) :
    E.coupled G n := by
  intro i hi t
  have he := ((IdentDistrib.pi h hind hind').comp (hf i hi)).measure_mem_eq
    (measurableSet_Ioi (a := t))
  rw [hX i hi, hY i hi]
  exact congrArg ENNReal.toReal he

end AHT.Size.Coupling
