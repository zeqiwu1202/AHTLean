import AHT.Power.OffDiagonal

/-!
# External canonical U-statistic inequality and its parameter conditions

Giné and Nickl, Mathematical Foundations of Infinite-Dimensional Statistical
Models (2016), pp. 175–176, 180, Theorem 3.4.8, equations (3.141)–(3.147)
and (3.159). Here the external input is the symmetric iid corollary with
one universal constant. Apply the displayed bound to both signs of the
kernel, with factor 2/n since the statistic sums over ordered pairs.
The four coefficients below bound the envelope, the conditional second
moment, the unconditional second moment and the bilinear form respectively.
There is no reference to a model, a score, a sieve or a choice of rates.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory

variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {n : ℕ}

def orderedU (H : Z → Z → ℝ) (z : Fin n → Z) :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, H (z i) (z j)) / n

structure KernelBounds (μ : Measure Z) (H : Z → Z → ℝ) (A B C D : ℝ) : Prop where
  nonnegative : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D
  measurable : Measurable (Function.uncurry H)
  symmetric : ∀ x y, H x y = H y x
  canonical : ∀ x, ∫ y, H x y ∂μ = 0
  envelope : ∀ x y, |H x y| ≤ A
  conditional : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ B^2
  second : ∫ z, H z.1 z.2 ^ 2 ∂μ.prod μ ≤ C^2
  operator : ∀ a b : Z → ℝ, MemLp a 2 μ → MemLp b 2 μ →
    (∫ x, a x ^ 2 ∂μ) ≤ 1 → (∫ y, b y ^ 2 ∂μ) ≤ 1 →
    |∫ x, ∫ y, a x * b y * H x y ∂μ ∂μ| ≤ D

/-- Named proposition for the published inequality. It must be supplied
explicitly wherever it is used. -/
def GineNickl (Ω Z : Type*) [MeasurableSpace Ω] [MeasurableSpace Z] (c : ℝ) : Prop :=
  0 < c ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ), 2 ≤ n →
    ∀ z : Fin n → Ω → Z, (∀ i, Measurable (z i)) → iIndepFun z P →
    (∀ i, P.map (z i) = μ) → ∀ H A B C D, KernelBounds μ H A B C D →
    ∀ t : ℝ, 0 < t → P.real {ω |
      c * (C*Real.sqrt t + D*t + B*(t*Real.sqrt t)/Real.sqrt n + A*t^2/n) <
        |orderedU H (fun i => z i ω)|} ≤ 2 * Real.exp (1-t)

end
end AHT.Power
