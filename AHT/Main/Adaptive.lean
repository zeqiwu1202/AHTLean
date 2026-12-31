import AHT.Core.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! From the selected-pair and simultaneous statistic estimates to
Theorem 3.2(ii). H n i is the *restricted* sieve. A fit is allowed to
depend on the entire sample. No independence of selection and fit is used. -/
open Filter MeasureTheory Real Topology
noncomputable section
namespace AHT
universe u v

structure Adaptive (Z : Type u) [MeasurableSpace Z] where
  H : ℕ → ℕ → Type v
  selected : ∀ n, ℕ → Set (Fin n → Z)
  critical : ∀ n, ℕ → (Fin n → Z) → ℝ
  stat : ∀ n i, (Fin n → Z) → H n i → ℝ
  fit : ∀ n i, (Fin n → Z) → H n i
  selected_meas : ∀ n i, MeasurableSet (selected n i)
  critical_meas : ∀ n i, Measurable (critical n i)
  fitted_meas : ∀ n i, Measurable (fun x => stat n i x (fit n i x))

namespace Adaptive
variable {P : Type*} {Z : Type u} [MeasurableSpace Z] (A : Adaptive Z)

def rejection (n : ℕ) : Set (Fin n → Z) :=
  {x | ∃ i, x ∈ A.selected n i ∧ A.critical n i x < A.stat n i x (A.fit n i x)}

theorem rejection_meas (n : ℕ) : MeasurableSet (A.rejection n) := by
  rw [rejection, Set.setOf_exists]
  exact MeasurableSet.iUnion fun i => (A.selected_meas n i).inter
    (measurableSet_lt (A.critical_meas n i) (A.fitted_meas n i))

def test (n : ℕ) := Test.event (A.rejection n) (A.rejection_meas n)
theorem binary (n : ℕ) : (A.test n).binary := Test.event_binary _ _

theorem test_eq (n : ℕ) : {x | (A.test n).reject x = 1} = A.rejection n := by
  ext x
  by_cases hx : x ∈ A.rejection n <;> simp [test, Test.event, hx]

def band (n : ℕ) := √(log (log n))

theorem band_pos : ∀ᶠ n in atTop, 0 < band n := by
  have h := (tendsto_log_atTop.comp (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0
  filter_upwards [h] with n hn using sqrt_pos.mpr hn

/-- The deterministic inequality used after choosing a sufficiently
large constant. The growth assumption is a lower bound only. -/
theorem beats_critical {a b C c m t δ v d w q : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hlarge : C < m) (hsep : b < c * (m - C)^2 * a)
    (hsignal : a * t ≤ d * δ^2) (hv : (m - C) * δ ≤ v)
    (hw : c * d * v^2 ≤ w) (hq : q ≤ b * t) : q < w := by
  have hp := sub_pos.mpr hlarge
  calc
    q ≤ b * t := hq
    _ < c * (m - C)^2 * a * t := mul_lt_mul_of_pos_right hsep ht
    _ = c * (m - C)^2 * (a * t) := by ring
    _ ≤ c * (m - C)^2 * (d * δ^2) := by gcongr
    _ = c * d * ((m - C) * δ)^2 := by ring
    _ ≤ c * d * v^2 := by gcongr
    _ ≤ w := hw

theorem choose_constant {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b C m₀ : ℝ) :
    ∃ m, 0 < m ∧ m₀ ≤ m ∧ C < m ∧ b < c * (m-C)^2 * a := by
  let m := max (max 1 m₀) (C + √(b / (c*a)) + 1)
  have h₁ : max 1 m₀ ≤ m := le_max_left _ _
  have h₂ : C + √(b / (c*a)) + 1 ≤ m := le_max_right _ _
  have hs := sqrt_nonneg (b / (c*a))
  have hs' : b / (c*a) ≤ (√(b / (c*a)))^2 := by
    rcases le_total 0 (b / (c*a)) with hp | hp
    · exact (Real.sq_sqrt hp).symm.le
    · exact hp.trans (sq_nonneg _)
  have hb : b / (c*a) < (m-C)^2 :=
    hs'.trans_lt (pow_lt_pow_left₀ (by linarith) hs (by decide))
  rw [div_lt_iff₀ (by positivity)] at hb
  exact ⟨m, zero_lt_one.trans_le ((le_max_left _ _).trans h₁),
    (le_max_right _ _).trans h₁, by linarith, by linarith⟩
end Adaptive
end AHT
