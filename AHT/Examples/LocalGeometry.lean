import AHT.Examples.Direction
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Averaging a localized function along index level sets -/

open Real Finset AHT.Power MeasureTheory
noncomputable section
namespace AHT.Examples.SingleIndex
open Dyadic

variable {n : ℕ} {β z : Fin n → ℝ} {δ σ : ℝ} {s : Half}

def center (β : Fin n → ℝ) (σ : ℝ) (i : Fin n) := σ * vertex β i

def shift (β : Fin n → ℝ) (σ s : ℝ) (z : Fin n → ℝ) (i : Fin n) :=
  z i - s * center β σ i

def loc (β : Fin n → ℝ) (σ δ : ℝ) (z : Fin n → ℝ) (i : Fin n) :=
  center β σ i + δ * z i

def cutoff (φ χ : (Fin n → ℝ) → ℝ) (β : Fin n → ℝ) (σ δ : ℝ) (z : Fin n → ℝ) :=
  χ z * (φ (loc β σ δ z) - φ (center β σ))

theorem center_abs (β : Fin n → ℝ) (hσ : |σ| = 1) (i : Fin n) :
    |center β σ i| = 1 := by
  simp only [center,abs_mul,hσ,one_mul,vertex]
  split <;> norm_num

theorem shift_index (hb : UnitOne β) (hz : index β z = 0) (σ s : ℝ) :
    index β (shift β σ s z) = -s * σ := by
  have hh := vertex_eval β σ
  rw [show (∑ i, |β i|) = 1 from hb, mul_one] at hh
  simp only [index, shift,mul_sub,sum_sub_distrib]
  rw [show ∑ i, β i * z i = 0 from hz, zero_sub]
  have he : ∑ i, β i * (s * center β σ i) = s * σ := by
    conv_rhs => rw [← hh,index,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [center]
    ring
  rw [he,neg_mul]

theorem loc_index (hb : UnitOne β) (hz : index β z = 0) (σ s δ : ℝ) :
    index β (loc β σ δ (shift β σ s z)) = σ * (1 - δ*s) := by
  have hh := vertex_eval β σ
  rw [show (∑ i, |β i|) = 1 from hb,mul_one] at hh
  have he : index β (loc β σ δ (shift β σ s z)) =
      index β (center β σ) + δ * index β (shift β σ s z) := by
    rw [index,index,index,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [loc]
    ring
  rw [he,shift_index hb hz,show index β (center β σ) = σ from hh]
  ring

theorem cube (β : Fin n → ℝ) (hσ : |σ| = 1) (hz : ∀ i, |z i| ≤ 1/2)
    (hd : 0 ≤ δ) (h1 : δ ≤ 1) (s : Half) (i : Fin n) :
    |shift β σ s z i| ≤ 3/2 ∧ |loc β σ δ (shift β σ s z) i| ≤ 1 := by
  have hs : 0 ≤ s.val := by linarith [s.property.1]
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_mul, center_abs β hσ,abs_of_nonneg hs]
    linarith [hz i,s.property.2]
  · have he : loc β σ δ (shift β σ s z) i =
        (1-δ*s.val) * center β σ i + δ * z i := by unfold loc shift; ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, center_abs β hσ,abs_of_nonneg
      (sub_nonneg.mpr (mul_le_one₀ h1 hs s.property.2)),
      abs_mul,abs_of_nonneg hd]
    nlinarith [hz i,s.property.1]

/-- The cutoff can be chosen to equal 1 on the fixed enlarged cube.
The probability measure is supported on the orthogonal cross-section. -/
theorem averaging {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {E : Z → Fin n → ℝ} {φ χ : (Fin n → ℝ) → ℝ} {f : ℝ → ℝ}
    (hb : UnitOne β) (hσ : |σ| = 1) (hd : 0 ≤ δ) (h1 : δ ≤ 1)
    (hE : ∀ᵐ y ∂μ, index β (E y) = 0 ∧ ∀ i, |E y i| ≤ 1/2)
    (hχ : ∀ z : Fin n → ℝ, (∀ i, |z i| ≤ 3/2) → χ z = 1)
    (hφ : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) → φ x = f (index β x)) (s : Half) :
    (∫ y, cutoff φ χ β σ δ (shift β σ s (E y)) ∂μ) =
      f (σ * (1-δ*s)) - f σ := by
  have hc : index β (center β σ) = σ := by
    have h := vertex_eval β σ
    rw [show (∑ i, |β i|) = 1 from hb,mul_one] at h
    exact h
  apply Eq.trans _ (show (∫ _ : Z, f (σ * (1-δ*s)) - f σ ∂μ) = _ by simp)
  apply integral_congr_ae
  filter_upwards [hE] with y hy
  have hh := cube β hσ hy.2 hd h1 s
  rw [cutoff,hχ _ (fun i => (hh i).1),one_mul,hφ _ (fun i => (hh i).2),
    hφ _ (fun i => (center_abs β hσ i).le),hc,loc_index hb hy.1]

end AHT.Examples.SingleIndex
