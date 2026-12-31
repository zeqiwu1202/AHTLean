import AHT.Core.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The weight partition in Lemma B.7, including mass zero cells. -/
open Finset MeasureTheory Set
noncomputable section
namespace AHT.Dyadic
variable {Ω : Type*} [MeasurableSpace Ω] (q : Ω → ℝ)

/-- For positive j the strict lower endpoint is equivalent to
2^(j-1) < |q|. The bottom interval contains zero. -/
def cell (j : ℕ) := {z | |q z| ≤ 2^j ∧ (j = 0 ∨ (2:ℝ)^j < 2 * |q z|)}

def weight (j : ℕ) (z : Ω) := (cell q j).indicator (fun x => q x / 2^j) z

theorem cell_meas (hm : Measurable q) (j : ℕ) : MeasurableSet (cell q j) := by
  have ha : Measurable (fun z => |q z|) := continuous_abs.measurable.comp hm
  by_cases hj : j = 0
  · simp only [cell, hj, true_or, and_true]
    exact measurableSet_le ha measurable_const
  · simp only [cell, hj, false_or]
    exact (measurableSet_le ha measurable_const).inter
      (measurableSet_lt measurable_const (measurable_const.mul ha))

theorem weight_meas (hm : Measurable q) (j : ℕ) : Measurable (weight q j) :=
  (hm.div_const _).indicator (cell_meas q hm j)

omit [MeasurableSpace Ω] in
theorem weight_abs (j : ℕ) (z : Ω) : |weight q j z| ≤ 1 := by
  by_cases hz : z ∈ cell q j
  · rw [weight, indicator_of_mem hz, abs_div, abs_of_pos (show 0 < (2 : ℝ)^j by positivity)]
    exact (div_le_one (by positivity)).mpr hz.1
  · simp [weight, hz]

omit [MeasurableSpace Ω] in
theorem unique {j k : ℕ} {z : Ω} (hj : z ∈ cell q j) (hk : z ∈ cell q k) : j = k := by
  have h {i l : ℕ} (hi : z ∈ cell q i) (hl : z ∈ cell q l) : ¬ i < l := by
    intro hlt
    have hp : (2:ℝ)^(i+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) hlt
    rw [pow_succ] at hp
    have he := hl.2.resolve_left (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hlt))
    linarith [hi.1]
  exact le_antisymm (not_lt.mp (h hk hj)) (not_lt.mp (h hj hk))

omit [MeasurableSpace Ω] in
theorem index {H : ℕ} {z : Ω} (h : |q z| ≤ (2:ℝ)^H) :
    ∃ j ∈ Finset.range (H+1), z ∈ cell q j := by
  have hx : ∃ j : ℕ, |q z| ≤ 2^j := ⟨H, h⟩
  refine ⟨Nat.find hx, mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hx h)),
    Nat.find_spec hx, ?_⟩
  cases he : Nat.find hx with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    have hn : ¬ |q z| ≤ (2:ℝ)^k := Nat.find_min hx (by omega : k < Nat.find hx)
    rw [pow_succ]
    linarith [not_le.mp hn]

omit [MeasurableSpace Ω] in
theorem reconstruct {H : ℕ} {z : Ω} (h : |q z| ≤ (2:ℝ)^H) :
    ∑ j ∈ Finset.range (H+1), 2^j * weight q j z = q z := by
  obtain ⟨j, hj, hz⟩ := index q h
  rw [sum_eq_single_of_mem j hj]
  · rw [weight, indicator_of_mem hz, mul_div_cancel₀ _ (by positivity)]
  · intro k _ hk
    have hn : z ∉ cell q k := fun ha => hk (unique q ha hz)
    simp [weight, hn]

omit [MeasurableSpace Ω] in
theorem pointwise_mass {H : ℕ} {z : Ω} (h : |q z| ≤ (2:ℝ)^H) :
    ∑ j ∈ Finset.range (H+1), (4:ℝ)^j * (cell q j).indicator 1 z ≤ 1 + 4 * q z ^ 2 := by
  obtain ⟨j, hj, hz⟩ := index q h
  rw [sum_eq_single_of_mem j hj]
  · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
    rcases hz.2 with rfl | hd
    · nlinarith [sq_nonneg (q z)]
    · have hh := pow_le_pow_left₀ (by positivity) hd.le 2
      rw [← pow_mul, mul_comm j, pow_mul, mul_pow, sq_abs] at hh
      norm_num at hh
      linarith
  · intro k _ hk
    have hn : z ∉ cell q k := fun ha => hk (unique q ha hz)
    simp [hn]

theorem mass (μ : Measure Ω) [IsProbabilityMeasure μ] {H : ℕ}
    (hm : Measurable q) (hq : MemLp q 2 μ) (hs : (∫ z, q z ^ 2 ∂μ) = 1)
    (h : ∀ z, |q z| ≤ (2:ℝ)^H) :
    ∑ j ∈ Finset.range (H+1), (4:ℝ)^j * μ.real (cell q j) ≤ 5 := by
  have hi (j : ℕ) : Integrable (fun z => (4:ℝ)^j * (cell q j).indicator 1 z) μ :=
    ((integrable_const (1 : ℝ)).indicator (cell_meas q hm j)).const_mul _
  have hi' : Integrable (fun z => 1 + 4 * q z ^ 2) μ :=
    (integrable_const _).add (hq.integrable_sq.const_mul _)
  have hu := integral_mono (integrable_finsetSum (Finset.range (H+1)) (fun j _ => hi j))
    hi' (fun z => pointwise_mass q (h z))
  rw [integral_finsetSum _ (fun j _ => hi j), integral_add (integrable_const _)
    (hq.integrable_sq.const_mul _), integral_const_mul, hs] at hu
  simp_rw [integral_const_mul, integral_indicator_one (cell_meas q hm _)] at hu
  norm_num at hu
  exact hu

end AHT.Dyadic
