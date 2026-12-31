import AHT.Core.Uniform
import AHT.Consequences.Regimes

/-! # Power under the structural distance in the point-identified model -/

namespace AHT
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Problem

variable {P Z : Type*} [MeasurableSpace Z] (M : Problem P Z)

/-- Only the metric defining separated alternatives changes. -/
def withDistance (r : P → ℝ) : Problem P Z := { M with distance := r }

theorem power_transfer (T : ∀ n, Test (Fin n → Z)) (r : P → ℝ)
    (d δ : ℕ → ℝ) (h : ∀ᶠ n in atTop, ∀ p, d n ≤ r p → δ n ≤ M.distance p)
    (hp : Tendsto (M.power T δ) atTop (𝓝 1)) :
    Tendsto ((M.withDistance r).power T d) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with n hn
    rw [power_eq,power_eq]
    apply sub_le_sub_left
    exact (M.withDistance r).miss_le _ (M.miss_nonneg _ _)
      fun p hp => M.le_miss _ (hn p hp)
  · filter_upwards with n
    rw [power_eq]
    exact sub_le_self _ ((M.withDistance r).miss_nonneg _ _)

end Problem

namespace Classes

variable {I P Z : Type*} [MeasurableSpace Z] (H : Classes I)

def structural {E : Type*} [NormedAddCommGroup E] (x : I → E) (h : I) :=
  H.separation (fun φ => x φ - x h)

theorem link_implication {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : I → E} {m : I → F} {h : I} {C a : ℝ}
    (hC : 0 < C) (ha : 0 < a)
    (link : ∀ φ ∈ H.restricted, ‖x φ - x h‖ ≤ C * ‖m φ‖^a) {r : ℝ}
    (hr : C * r^a ≤ H.structural x h) : r ≤ H.separation m := by
  rw [le_separation_iff]
  intro φ hφ
  have he := (hr.trans (H.separation_le _ hφ)).trans (link φ hφ)
  by_contra! hn
  exact (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hn ha) hC).not_ge he

theorem linked_power {E F : P → Type*}
    [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedAddCommGroup (F p)]
    (law : P → ProbabilityMeasure Z) (x : ∀ p, I → E p) (m : ∀ p, I → F p)
    (h : P → I) (T : ∀ n, Test (Fin n → Z))
    {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 ≤ δ n)
    {C a M : ℝ} (hC : 0 < C) (ha : 0 < a) (hM : 0 < M)
    (link : ∀ p, ∀ φ ∈ H.restricted, ‖x p φ - x p (h p)‖ ≤ C * ‖m p φ‖^a)
    (hp : Tendsto ((Problem.ofMoments H F law m).power T (fun n => M * δ n)) atTop (𝓝 1)) :
    Tendsto (((Problem.ofMoments H F law m).withDistance (fun p => H.structural (x p) (h p))).power
      T (fun n => C * M^a * (δ n)^a)) atTop (𝓝 1) := by
  refine Problem.power_transfer _ _ _ _ _ ?_ hp
  filter_upwards [hδ] with n hn p hr
  exact H.link_implication hC ha (link p) (r := M * δ n)
    (by rw [Real.mul_rpow hM.le hn,← mul_assoc]; exact hr)

end Classes

theorem Smoothness.structural_classical (s : Smoothness)
    {p a d : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hd : 0 < d)
    (hw : s.w = (p + a)/d) (hq : s.q ≤ 1/(2*s.w)) :
    (fun n => (s.δ n)^(p/(p+a))) =ᶠ[atTop]
      fun n : ℕ => (√(Real.log (Real.log (n:ℝ))) / n)^(2*p/(4*(p+a)+d)) := by
  filter_upwards [s.classical hq] with n hn
  rw [hn,dense,← Real.rpow_mul (by positivity),hw]
  congr 1
  field_simp

end
end AHT
