import AHT.Core.Testing
import AHT.Core.Rates

/-! Theorem 3.1, combining the three experiments.
The three bounds are separate arguments of the reduction, not axioms.
The maximizing term can change arbitrarily often. -/
open Filter Topology
noncomputable section
namespace AHT

def denseRate (w : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-2 * w / (4 * w + 1))
def boundaryRate (s w : ℝ) (n : ℕ) : ℝ :=
  (n / Real.log n) ^ (-(max s w) / (2 * max s w + 1)) * ((Real.log n) ^ 2)⁻¹
def thresholdRate (s : ℝ) (n : ℕ) : ℝ :=
  (n / Real.log n) ^ (-s / (s + 1)) * (Real.log n)⁻¹
def lowerRate (s w : ℝ) (n : ℕ) :=
  max (max (denseRate w n) (boundaryRate s w n)) (thresholdRate s n)

theorem lowerRate_nonneg (s w : ℝ) (n : ℕ) : 0 ≤ lowerRate s w n :=
  le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    ((le_max_left (denseRate w n) _).trans (le_max_left _ _))

namespace Problem
variable {P Z : Type*} [MeasurableSpace Z] (M : Problem P Z)

def lowerBound (ρ : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ c > (0 : ℝ), α < liminf (fun n => M.minimax n (c * ρ n)) atTop

def randomBound (ρ : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ c > (0 : ℝ), α < liminf (fun n => M.randomized n (c * ρ n)) atTop

def riskToOne (ρ : ℕ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), Tendsto (fun n => M.randomized n (c * ρ n)) atTop (𝓝 1)

variable {ρ σ : ℕ → ℝ} {α : ℝ}

theorem randomBound_of_riskToOne (ha : α < 1) (h : M.riskToOne ρ) :
    M.randomBound ρ α := by
  obtain ⟨c, hc, ht⟩ := h
  exact ⟨c, hc, ht.liminf_eq.symm ▸ ha⟩

theorem lowerBound_of_randomBound (h : M.randomBound ρ α) : M.lowerBound ρ α := by
  obtain ⟨c, hc, hl⟩ := h
  obtain ⟨b, hb, hbl⟩ := exists_between hl
  refine ⟨c, hc, hb.trans_le (le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop fun n => M.minimax_le n _) ?_)⟩
  filter_upwards [eventually_lt_of_lt_liminf hbl
    (isBoundedUnder_of_eventually_ge (.of_forall fun n => M.randomized_nonneg n _))] with n hn
  exact hn.le.trans (M.randomized_le_minimax n _)

/-- Only one of the rates needs to be nonnegative. -/
theorem randomBound_max (hρ : ∀ n, 0 ≤ ρ n)
    (h₁ : M.randomBound ρ α) (h₂ : M.randomBound σ α) :
    M.randomBound (fun n => max (ρ n) (σ n)) α := by
  obtain ⟨c, hc, hl⟩ := h₁
  obtain ⟨d, hd, hk⟩ := h₂
  obtain ⟨b, hb, hbk⟩ := exists_between (lt_min hl hk)
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.mp hbk
  refine ⟨min c d, lt_min hc hd, hb.trans_le (le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop fun n =>
      (M.randomized_le_minimax n _).trans (M.minimax_le n _)) ?_)⟩
  filter_upwards [eventually_lt_of_lt_liminf hb₁
    (isBoundedUnder_of_eventually_ge (.of_forall fun n => M.randomized_nonneg n _)),
    eventually_lt_of_lt_liminf hb₂
    (isBoundedUnder_of_eventually_ge (.of_forall fun n => M.randomized_nonneg n _))]
    with n h₁ h₂
  rcases le_total (σ n) (ρ n) with h | h
  · rw [max_eq_left h]
    exact h₁.le.trans (M.randomized_antitone n (mul_le_mul_of_nonneg_right
      (min_le_left c d) (hρ n)))
  · rw [max_eq_right h]
    exact h₂.le.trans (M.randomized_antitone n (mul_le_mul_of_nonneg_right
      (min_le_right c d) ((hρ n).trans h)))

theorem finite_lower_reduction {s w : ℝ} (ha : α < 1)
    (dense : M.randomBound (denseRate w) α)
    (boundary : M.riskToOne (boundaryRate s w))
    (threshold : M.riskToOne (thresholdRate s)) :
    M.lowerBound (lowerRate s w) α := by
  have hd : ∀ n, 0 ≤ denseRate w n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h := M.randomBound_max hd dense (M.randomBound_of_riskToOne ha boundary)
  exact M.lowerBound_of_randomBound
    (M.randomBound_max (fun n => (hd n).trans (le_max_left _ _)) h
      (M.randomBound_of_riskToOne ha threshold))

end Problem
end AHT
