import AHT.LowerBound.DenseSigns

/-! Exact cross moments for the paired-sign likelihood and a bound on the
second moment of its sample mixture centered at one. -/
noncomputable section
open MeasureTheory Finset Real
namespace AHT.LowerBound.Dense

variable {K n : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

def signal (U : Fin K → Z → ℝ) (θ : Fin K → Bool) (z : Z) :=
  ∑ k, sign (θ k) * U k z

structure Experiment (μ : Measure Z) (K : ℕ) where
  U : Fin K → Z → ℝ
  square : ∀ k, MemLp (U k) 2 μ
  mean : ∀ k, ∫ z, U k z ∂μ = 0
  separated : ∀ k l, l ≠ k → ∀ z, U k z * U l z = 0
  positive : ∀ θ z, 0 ≤ 1 + signal U θ z

namespace Experiment
variable (E : Experiment μ K)

def v (k : Fin K) := ∫ z, (E.U k z)^2 ∂μ

def likelihood (θ : Fin K → Bool) (z : Z) := 1 + signal E.U θ z

def mixture (n : ℕ) (x : Fin n → Z) := ∑ θ, mass θ * ∏ i, E.likelihood θ (x i)

theorem signal_mem (θ : Fin K → Bool) : MemLp (signal E.U θ) 2 μ :=
  memLp_finsetSum _ (fun k _ => (E.square k).const_mul _)

theorem diagonal (θ φ : Fin K → Bool) (z : Z) : signal E.U θ z * signal E.U φ z =
    ∑ k, sign (θ k) * sign (φ k) * (E.U k z)^2 := by
  rw [signal, signal, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_sum, sum_eq_single_of_mem k (mem_univ k)]
  · ring
  intro l _ hl
  rw [mul_mul_mul_comm, E.separated k l hl, mul_zero]

variable [IsProbabilityMeasure μ]

theorem signal_zero (θ : Fin K → Bool) : ∫ z, signal E.U θ z ∂μ = 0 := by
  unfold signal
  rw [integral_finsetSum _ (fun k _ =>
    ((E.square k).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, E.mean, mul_zero, sum_const_zero]

theorem likelihood_integral (θ : Fin K → Bool) : ∫ z, E.likelihood θ z ∂μ = 1 := by
  unfold likelihood
  rw [integral_add (integrable_const _) ((E.signal_mem θ).integrable (by norm_num)),
    E.signal_zero]
  simp

theorem cross_moment (θ φ : Fin K → Bool) :
    Integrable (fun z => E.likelihood θ z * E.likelihood φ z) μ ∧
    ∫ z, E.likelihood θ z * E.likelihood φ z ∂μ = cross E.v θ φ := by
  have he (z : Z) : E.likelihood θ z * E.likelihood φ z =
      E.likelihood θ z + signal E.U φ z +
        ∑ k, sign (θ k) * sign (φ k) * (E.U k z)^2 := by
    rw [← E.diagonal]
    unfold likelihood
    ring
  have hi : Integrable (E.likelihood θ) μ :=
    (integrable_const _).add ((E.signal_mem θ).integrable (by norm_num))
  have hj := (E.signal_mem φ).integrable (by norm_num)
  have hk (k : Fin K) (_ : k ∈ univ) := (E.square k).integrable_sq.const_mul
    (sign (θ k) * sign (φ k))
  simp only [he]
  refine ⟨(hi.add hj).add (integrable_finsetSum _ hk), ?_⟩
  have hin : Integrable (fun z => E.likelihood θ z + signal E.U φ z) μ := hi.add hj
  rw [integral_add hin (integrable_finsetSum _ hk),
    integral_add hi hj, E.likelihood_integral, E.signal_zero, add_zero,
    integral_finsetSum _ hk]
  simp only [integral_const_mul, cross, v]

theorem cross_nonneg (θ φ : Fin K → Bool) : 0 ≤ cross E.v θ φ := by
  rw [← (E.cross_moment θ φ).2]
  exact integral_nonneg (fun z => mul_nonneg (E.positive θ z) (E.positive φ z))

theorem sample_mem (θ : Fin K → Bool) :
    MemLp (fun x : Fin n → Z => ∏ i, E.likelihood θ (x i)) 2 (Measure.pi fun _ => μ) := by
  have h := Match.ratio_mem (n := n) (E.signal_mem θ) 1
  unfold Match.ratio at h
  simpa only [one_mul, likelihood] using h

theorem mixture_mem (n : ℕ) : MemLp (E.mixture n) 2 (Measure.pi fun _ => μ) :=
  memLp_finsetSum _ fun θ _ => (E.sample_mem θ).const_mul _

theorem mixture_integral (n : ℕ) : ∫ x, E.mixture n x ∂Measure.pi (fun _ => μ) = 1 := by
  unfold mixture
  rw [integral_finsetSum _ (fun θ _ =>
    ((E.sample_mem θ).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, integral_fintype_prod_eq_pow, E.likelihood_integral,
    one_pow, mul_one, mass_sum]

theorem mixture_second (n : ℕ) :
    ∫ x, E.mixture n x ^ 2 ∂Measure.pi (fun _ => μ) ≤ exp ((n:ℝ)^2/2 * ∑ k, E.v k^2) := by
  unfold mixture
  rw [AHT.mixture_second_moment μ n mass E.likelihood (fun a b => (E.cross_moment a b).1)]
  simp only [fun a b => (E.cross_moment a b).2]
  exact chi _ E.cross_nonneg n

theorem centered (n : ℕ) :
    ∫ x, (E.mixture n x - 1) ^ 2 ∂Measure.pi (fun _ => μ) ≤
      exp ((n:ℝ)^2/2 * ∑ k, E.v k^2) - 1 := by
  have hi := E.mixture_mem n
  have he (x : Fin n → Z) : (E.mixture n x - 1)^2 = E.mixture n x ^ 2 - 2 * E.mixture n x + 1 :=
    by ring
  have hj := (hi.integrable (by norm_num)).const_mul (2:ℝ)
  simp only [he]
  rw [integral_add (hi.integrable_sq.sub' hj) (integrable_const _),
    integral_sub hi.integrable_sq hj, integral_const_mul, E.mixture_integral]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [E.mixture_second n]

end Experiment
end AHT.LowerBound.Dense
