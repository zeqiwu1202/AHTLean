import AHT.Motivation.Fixed
import AHT.Size.Projector

/-! Normalization of the population-instrument statistic in Section 2.3. -/
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Motivation
open Size
variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ] {h : H}
    {j : ℕ} {b : W → EuclideanSpace ℝ (Fin j)} {G J : ℝ}

def empirical (D : Design H X W Z) (b : W → E j) (h : H) (n : ℕ) (z : Fin n → Z) :=
  (n:ℝ)⁻¹ • ∑ i, D.score h (z i) • b (D.w (z i))

def statistic (D : Design H X W Z) (b : W → E j) (h : H) (n : ℕ) (z : Fin n → Z) : ℝ :=
  (n : ℝ) / weight D.τ * ‖empirical D b h n z‖^2

theorem normalization (n : ℕ) (z : Fin n → Z) :
    ‖normalSum (standardized D b h) n z‖ ^ 2 = statistic D b h n z := by
  have he : (∑ i, standardized D b h (z i)) =
      (√(weight D.τ))⁻¹ • ∑ i, D.score h (z i) • b (D.w (z i)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [standardized, smul_smul,div_eq_inv_mul]
  unfold normalSum statistic empirical
  rw [he]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow, sq_abs,inv_pow,
    sq_sqrt (Nat.cast_nonneg _),sq_sqrt (weight_pos D).le]
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  have hv := weight_pos D
  field_simp

theorem chisquare (p : Projected D μ b G J) (hz : D.moment μ h = 0) :
    TendstoInDistribution (statistic D b h) atTop (fun x => ‖x‖^2)
      (sample μ) (stdGaussian (E j)) := by
  have h' := (vector_limit p hz).continuous_comp
    (g := fun x => ‖x‖ ^ 2) (by fun_prop)
  have he : (fun n => (fun x => ‖x‖ ^ 2) ∘ (normalSum (standardized D b h) n)) =
      statistic D b h := funext fun n => funext (normalization n)
  rw [he] at h'
  exact h'

theorem chisquare_projected (p : Projected D μ b G J) (hz : D.moment μ h = 0)
    {r : ℕ} (A : E j →L[ℝ] E r)
    (ha : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _) :
    TendstoInDistribution (statistic D (A ∘ b) h) atTop (fun x => ‖x‖^2)
      (sample μ) (stdGaussian (E r)) :=
  chisquare (p.project A ha) hz

end AHT.Motivation
