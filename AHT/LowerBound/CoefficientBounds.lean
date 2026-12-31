import AHT.LowerBound.Distance

/-! Absolute bounds in the expansion of the conditional response.
All integrals use the normalized X marginal. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Model
open Design Response Separation

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (P : Model d J μ)

theorem first_mass (j : Fin J) : J * μ.real (P.A.E₁ j) ≤ 1 := by
  have hd : Pairwise (Function.onFun Disjoint P.A.E) := fun _ _ hj => P.A.disjoint _ _ hj
  have h : μ.real (⋃ k, P.A.E k) ≤ 1 := measureReal_le_one
  rw [measureReal_iUnion_fintype hd P.balanced.measurable] at h
  obtain ⟨v,hv⟩ := P.balanced.equal
  simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  refine le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (P.A.first j)) (Nat.cast_nonneg J)) ?_
  rw [hv]
  exact h

theorem a_le (φ : X → ℝ) (j : Fin J) : J * (P.coeff φ).a j ≤ P.K := by
  have h : |(P.coeff φ).a j| ≤ P.K * μ.real (P.A.E₁ j) := by
    change |∫ x, (P.A.E₁ j).indicator (fun y => clipped 0 P.K (φ y - P.h₀ y)) x ∂μ| ≤ _
    rw [integral_indicator (P.balanced.first j),← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro x _
    rw [Real.norm_eq_abs,clipped,abs_of_nonneg (le_min (le_max_right _ _) P.K₀)]
    exact min_le_right _ _
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Nat.cast_nonneg J)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right P.K₀ (P.first_mass j)

theorem sum_a (φ : X → ℝ) : (∑ j, (P.coeff φ).a j) ∈ Set.Icc 0 P.K := by
  have hp : (0:ℝ) < J := by exact_mod_cast P.G.count
  refine ⟨sum_nonneg (fun j _ => P.local_nonneg φ j), ?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  convert sum_le_sum (s := univ) (fun j _ => P.a_le φ j) using 1
  simp

theorem even_coeff (φ : X → ℝ) (j : Fin J) :
    |P.ν / 2 * (J * (P.coeff φ).a j - ∑ k, (P.coeff φ).a k)| ≤ P.ν * P.K := by
  have hp := P.ν₀
  have h := P.sum_a φ
  have hj := mul_nonneg (Nat.cast_nonneg J) (P.local_nonneg φ j)
  have hi := P.a_le φ j
  rw [abs_mul,abs_of_pos (show 0 < P.ν / 2 by positivity)]
  have he : |J * (P.coeff φ).a j - ∑ k, (P.coeff φ).a k| ≤ P.K := by
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  exact mul_le_mul (by linarith) he (abs_nonneg _) hp.le

theorem cap_le (φ : X → ℝ) : (P.coeff φ).cap ≤ P.M := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  change ‖∫ x, (P.A.geo.indicator (fun y => cap (P.t y) P.M (φ y - P.h₀ y))) x ∂μ‖ ≤ _
  rw [integral_indicator P.balanced.geo]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (C := P.M) ?_).trans
    (mul_le_of_le_one_right P.M₀ measureReal_le_one)
  intro x _
  rw [Real.norm_eq_abs,cap,abs_of_nonneg (le_min (abs_nonneg _) P.M₀)]
  exact min_le_right _ _

theorem odd_coeff (φ : X → ℝ) (j : Fin J) :
    |oddCoeff (P.coeff φ) (c₀ P.G.bound) P.ν (some j)| ≤
      c₀ P.G.bound * P.ν * (P.K + P.M) / √J := by
  have h := c₀_pos P.G.bound
  have hp := P.ν₀
  have hv := add_nonneg (mul_nonneg (Nat.cast_nonneg J) (P.local_nonneg φ j)) (P.cap_nonneg φ)
  rw [oddCoeff,abs_of_nonneg (mul_nonneg (by positivity) hv),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (P.a_le φ j) (P.cap_le φ)) (by positivity))
    (Real.sqrt_nonneg _)

variable {φ : X → ℝ} (hφ : P.Candidate φ)
include hφ

omit [IsProbabilityMeasure μ] in
theorem diff_bound (x : X) : |φ x - P.h₀ x| ≤ 2*P.B := by
  linarith [abs_sub (φ x) (P.h₀ x),hφ.2 x,P.h₀_bdd x]

theorem offset_bound : |(P.coeff φ).offset| ≤ 2*P.B := by
  change |∫ x, (P.A.aux ∪ P.A.geo).indicator (fun y => φ y - P.h₀ y) x ∂μ| ≤ _
  rw [integral_indicator (P.balanced.aux.union P.balanced.geo),← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (C := 2*P.B)
    (fun x _ => by rw [Real.norm_eq_abs]; exact P.diff_bound hφ x)).trans
      (mul_le_of_le_one_right (by linarith [P.B₀]) measureReal_le_one)

theorem rem_bound : |(P.coeff φ).rem| ≤ 2*P.B + P.T := by
  change |∫ x, P.A.geo.indicator (fun y => excess (P.t y) P.M (φ y - P.h₀ y)) x ∂μ| ≤ _
  rw [integral_indicator P.balanced.geo,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (C := 2*P.B + P.T)
    ?_).trans (mul_le_of_le_one_right (by linarith [P.B₀,P.T₀]) measureReal_le_one)
  intro x _
  rw [Real.norm_eq_abs,excess,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_sub (φ x - P.h₀ x) (P.t x),P.diff_bound hφ x,P.t_bdd x,P.M₀])
    (by linarith [P.B₀,P.T₀])

end AHT.LowerBound.Model
