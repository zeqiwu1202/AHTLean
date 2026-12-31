import AHT.Core.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Published empirical-process inputs at the level of a generic i.i.d.
sample. All are propositions to be supplied explicitly. No statement here
mentions sieves, thresholds, the design, or any of the rates in the paper. -/
open MeasureTheory Set Real
noncomputable section
namespace AHT.Empirical
universe u v
variable {Ω : Type u} {I : Type v} [MeasurableSpace Ω]

def iid (μ : Measure Ω) (n : ℕ) := Measure.pi fun _ : Fin n => μ
instance (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (iid μ n) := by unfold iid; infer_instance

def supSum (f : I → Ω → ℝ) (n : ℕ) (x : Fin n → Ω) :=
  ⨆ i, |∑ k, f i (x k)|

def center (μ : Measure Ω) (f : I → Ω → ℝ) (i : I) (z : Ω) :=
  f i z - ∫ y, f i y ∂μ

def expectedProcess (μ : Measure Ω) (f : I → Ω → ℝ) (n : ℕ) :=
  (∫ x, supSum (center μ f) n x ∂iid μ n) / √(n:ℝ)

/-- Bousquet (2002), Theorem 2.3, absolute supremum, second tail bound.
Here v is the common variance upper bound σ². The functions are centered.
doi:10.1016/S1631-073X(02)02292-6 -/
def Bousquet (Ω : Type u) [MeasurableSpace Ω] (I : Type v) [Countable I] [Nonempty I] : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (f : I → Ω → ℝ),
    (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ 1) →
    (∀ i, ∫ z, f i z ∂μ = 0) →
    ∀ v : ℝ, 0 < v → (∀ i, ∫ z, f i z ^ 2 ∂μ ≤ v) →
    ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 ≤ t →
      let m := ∫ x, supSum f n x ∂iid μ n
      (iid μ n).real {x | m + √(2*t*(n*v + 2*m)) + t/3 ≤ supSum f n x} ≤ exp (-t)

/-- A finite pointwise bracket cover. Widths are strict, as in Han's
definition. Use p = 1 or 2. The integral is the p-th power of the width. -/
def bracketCover (μ : Measure Ω) (f : I → Ω → ℝ) (p ε : ℝ) (k : ℕ) : Prop :=
  ∃ l r : Fin k → Ω → ℝ,
    (∀ j, Measurable (l j) ∧ Measurable (r j) ∧ (∀ z, l j z ≤ r j z) ∧
      Integrable (fun z => (r j z - l j z) ^ p) μ ∧
      (∫ z, (r j z - l j z) ^ p ∂μ) < ε ^ p) ∧
    ∀ i, ∃ j, ∀ z, f i z ∈ Icc (l j z) (r j z)

def bracketBound (μ : Measure Ω) (f : I → Ω → ℝ) (p ε b : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ log k ≤ b ∧ bracketCover μ f p ε k

/-- Han's convention log x = log (e ∨ x). The floor on the right agrees
with the polynomial bound at all chaining scales 0 < ε ≤ σ = 1. -/
def hanEntropy (μ : Measure Ω) (f : I → Ω → ℝ) (α L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
    log (max (exp 1) (k : ℝ)) ≤ max 1 (L * ε^(-α)) ∧ bracketCover μ f 1 ε k

theorem han_entropy {μ : Measure Ω} {f : I → Ω → ℝ} {α L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → bracketBound μ f 1 ε (L * ε^(-α))) :
    hanEntropy μ f α L := by
  intro ε hε
  obtain ⟨k,hk,hl,hc⟩ := h ε hε
  refine ⟨k,hk,?_,hc⟩
  rcases le_total (exp 1) (k : ℝ) with he|he
  · rw [max_eq_right he]
    exact hl.trans (le_max_right _ _)
  · rw [max_eq_left he,log_exp]
    exact le_max_left _ _

theorem han_scale {α L ε : ℝ} (ha : 1 < α) (hl : 1 ≤ L) (hε : ε ∈ Ioc (0:ℝ) 1) :
    max 1 (L * ε^(-α)) = L * ε^(-α) :=
  max_eq_right (one_le_mul_of_one_le_of_one_le hl
    (one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2 (by linarith)))

/-- Han (2021), Theorem 2.1(1), p = σ = 1, α > 1. We retain the
two smaller terms explicitly. The uniform constant is outside all
quantifiers for the law, class, sample size and indexing set.
doi:10.1214/21-AOS2049 -/
def HanOne (α L : ℝ) : Prop :=
  1 < α → 1 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (I : Type v) [Countable I] [Nonempty I] (f : I → Ω → ℝ),
      (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ 1) →
      hanEntropy μ f α L →
      ∀ n : ℕ, 0 < n → expectedProcess μ f n ≤
        C * ((n:ℝ)^((α-1)/(2*(α+1))) + 1 + (√(n:ℝ))⁻¹)

/-- Bracketing log cardinality, used only at scales with finite covers. -/
def logBracketing (μ : Measure Ω) (f : I → Ω → ℝ) (ε : ℝ) : ℝ :=
  sInf {b : ℝ | bracketBound μ f 2 ε b}

def process {n : ℕ} (μ : Measure Ω) (g : Ω → ℝ) (x : Fin n → Ω) : ℝ :=
  (∑ k, (g (x k) - ∫ z, g z ∂μ)) / √(n:ℝ)

def oscillation (f : I → Ω → ℝ) (i₀ : I) (z : Ω) := ⨆ i, |f i z - f i₀ z|

def positivePart {n : ℕ} (μ : Measure Ω) (f : I → Ω → ℝ) (e : I → ℝ)
    (x : Fin n → Ω) := ⨆ i, max (process μ (f i) x - e i) 0

/-- Van der Vaart and Wellner (1996), Lemma 2.14.3, p. 241, p = 1.
The norm is L²(P). Pointwise diameter ≤ δ gives a minimal partition
with one cell. Countability makes outer expectations ordinary integrals.
doi:10.1007/978-1-4757-2545-2 -/
def VanDerVaartWellner : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (I : Type v) [Countable I] [Nonempty I] (f : I → Ω → ℝ),
      (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ 1) →
      ∀ δ γ : ℝ, 0 ≤ γ → 3*γ < δ → (∀ i j z, |f i z - f j z| ≤ δ) →
      (∀ ε ∈ Ioc γ δ, ∃ b, bracketBound μ f 2 ε b) →
      IntegrableOn (fun ε => √(1 + logBracketing μ f ε)) (Ioc γ δ) volume →
      ∀ n : ℕ, 0 < n → ∃ e : I → ℝ, (∀ i, |e i| ≤ 8*γ*√(n:ℝ)) ∧
        ∀ i₀ : I, (∫ x, positivePart μ f e x ∂iid μ n) ≤ K *
          ((∫ ε in Ioc γ δ, √(1 + logBracketing μ f ε)) +
            (∫ x, |process μ (f i₀) x| ∂iid μ n) +
            (∫ x, |process μ (oscillation f i₀) x| ∂iid μ n))

end AHT.Empirical
