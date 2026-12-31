import AHT.Size.Oracle
import AHT.Size.Normal
import AHT.Size.DiagonalRate
import Mathlib.Probability.IdentDistribIndep

/-!
# Standardizing the order-two U-statistic for the external normal comparison

The only quantitative distributional inputs here are the two external
Berry–Esseen bounds. The mean, variance, finiteness of the fourth moment,
kernel degeneracy and fourth-moment discrepancy are proved separately.
-/

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size.Graph

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → V} {G J : ℝ}

def unitOracle (X : Fin n → Ω → V) (J : ℝ) (ω : Ω) :=
  oracle X J ω / √(Marginal.variance n)

theorem variance_pos (hn : 4 ≤ n) : 0 < Marginal.variance n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  exact zero_lt_one.trans_le (Moments.variance_ge h)

theorem Sample.integrable_fourth (h : Sample P X G J) :
    Integrable (fun ω => unitOracle X J ω ^ 4) P := by
  let H := fun (e : Edge (Fin n)) (ω : Ω) => dot (sample X ω) e
  have he (ω : Ω) : oracle X J ω = statistic univ H J ω := by
    have hs (k l : Fin n) : H (k,l) ω = H (l,k) ω := real_inner_comm _ _
    have hu := ordered_pairs univ (fun e => H e ω) hs
    rw [statistic, card_univ, Fintype.card_fin, ← hu]
    rfl
  have hi (q : Quad (Fin n)) : Integrable (product H q) P := h.integral_monomial q
  simp only [unitOracle, he, statistic, div_pow, mul_pow, product_sum]
  exact (((integrable_finsetSum _ (fun q _ => hi q)).const_mul _).div_const _).div_const _

variable [CompleteSpace V]

theorem Sample.unit_second (h : Sample P X G J) (hn : 4 ≤ n) (hJ : 0 < J) :
    (∫ ω, unitOracle X J ω ^ 2 ∂P) = 1 := by
  simp only [unitOracle, div_pow, integral_div, h.second_oracle (by omega : 0 < n) hJ,
    sq_sqrt (variance_pos hn).le, div_self (variance_pos hn).ne']

theorem Sample.degenerate (h : Sample P X G J) (v : V) (i : Fin n) :
    (∫ ω, ⟪v, X i ω⟫ ∂P) = 0 := by
  have hi : Integrable (X i) P :=
    (integrable_const G).mono' (h.meas i).aestronglyMeasurable (.of_forall (h.bound i))
  rw [integral_inner hi, h.centered, inner_zero_right]

/-- Döbler (2024), Corollary 2.2, specialized to the symmetric dot-product
kernel. Here the degree is two and the unit-variance statistic is written
as an ordered sum, i.e. twice the sum over unordered pairs. -/
def Dobler (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → V) (J : ℝ) : Prop :=
  4 ≤ n → 0 < J →
  (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i k, IdentDistrib (X i) (X k) P P) →
  (∀ i, Integrable (X i) P) →
  (∀ v : V, ∀ i, (∫ ω, ⟪v, X i ω⟫ ∂P) = 0) →
  Integrable (fun ω => (unitOracle X J ω)^4) P →
  (∫ ω, unitOracle X J ω ∂P) = 0 → (∫ ω, (unitOracle X J ω)^2 ∂P) = 1 →
  ∀ t : ℝ, |P.real {ω | unitOracle X J ω ≤ t} - Marginal.standardNormal.cdf t| ≤
    12 * √|(∫ ω, (unitOracle X J ω)^4 ∂P) - 3| + 38 / √(n : ℝ)

theorem Sample.normal_distance (h : Sample P X G J)
    (hn : 4 ≤ n) (hJ : 0 < J) (hi : ∀ i k, IdentDistrib (X i) (X k) P P)
    (hd : Dobler P X J) (t : ℝ) :
    |P.real {ω | oracle X J ω ≤ t} - Marginal.standardNormal.cdf (t / √(Marginal.variance n))| ≤
      12 * √|(∫ ω, (oracle X J ω)^4 ∂P) / (Marginal.variance n)^2 - 3| + 38 / √(n : ℝ) := by
  have hm : (∫ ω, unitOracle X J ω ∂P) = 0 := by
    unfold unitOracle
    rw [integral_div, h.centered_oracle, zero_div]
  have hs := variance_pos hn
  have hx (i : Fin n) : Integrable (X i) P :=
    (integrable_const G).mono' (h.meas i).aestronglyMeasurable (.of_forall (h.bound i))
  have he := hd hn hJ h.meas h.indep hi hx h.degenerate h.integrable_fourth hm
    (h.unit_second hn hJ) (t / √(Marginal.variance n))
  have hv : (√(Marginal.variance n))^4 = (Marginal.variance n)^2 := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt hs.le]
  simpa only [unitOracle, div_le_div_iff_of_pos_right (sqrt_pos.mpr hs), div_pow, integral_div,
    hv] using he


/-- A possibly different Euclidean space and sample for each slot. The
last two fields are the only distributional comparison assumptions. -/
structure Source (E : Experiment) (n i : ℕ) (D : ChiSquare) (C b : ℝ) where
  Space : Type
  [norm : NormedAddCommGroup Space]
  [inner : InnerProductSpace ℝ Space]
  [meas : MeasurableSpace Space]
  [borel : BorelSpace Space]
  [second : SecondCountableTopology Space]
  [complete : CompleteSpace Space]
  Z : Fin n → E.Ω → Space
  bound : ℝ
  sample : Sample E.P Z bound (D.s ^ 2)
  iid : ∀ j k, IdentDistrib (Z j) (Z k) E.P E.P
  envelope : bound ^ 2 ≤ C * D.s ^ 2
  statistic : E.oracle i = oracle Z (D.s ^ 2)
  dobler : Dobler E.P Z (D.s ^ 2)
  berryEsseen : ∀ t : ℝ, |Marginal.standardNormal.cdf (t / √2) - (1 - D.tail t)| ≤ b / D.s

attribute [instance] Source.norm Source.inner Source.meas Source.borel Source.second Source.complete

theorem Source.expansion {E : Experiment} {i : ℕ} {D : ChiSquare} {C b : ℝ}
    (S : Source E n i D C b) (hC : 1 ≤ C) :
    Moments.Expansion n (D.s^2) (C^2) (Marginal.fourth E i) :=
  S.sample.oracle_expansion (pow_pos D.spos _) hC S.envelope S.statistic

theorem Source.comparisons {E : Experiment} {i : ℕ} {D : ChiSquare} {C b : ℝ}
    (S : Source E n i D C b) (hn : 4 ≤ n) :
    Marginal.Comparisons E n i D Marginal.standardNormal b := by
  refine ⟨fun t => ?_, S.berryEsseen⟩
  unfold Marginal.cdf Marginal.fourth
  rw [S.statistic]
  exact S.sample.normal_distance hn (pow_pos D.spos _) S.iid S.dobler t

/-- All gridwise inputs for the marginal approximation reduced to a
sample representation and the two external distributional bounds. -/
theorem marginal_data {E : ℕ → Experiment} {G : Grid} {C b : ℝ}
    (hC : 1 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
      (G.law n i).s ^ 2 = (G.law n 0).s ^ 2 * 2 ^ i ∧ (G.law n i).s ^ 2 ≤ n)
    (hs : ∀ᶠ n in atTop, ∀ i ∈ G.slots n, Nonempty (Source (E n) n i (G.law n i) C b)) :
    Marginal.Data E G Marginal.standardNormal (C^2) b := by
  refine ⟨sq_nonneg _, hb, hd, ?_, ?_⟩
  · filter_upwards [hs] with n hn
    intro i hi
    exact (Classical.choice (hn i hi)).expansion hC
  · filter_upwards [hs, eventually_ge_atTop 4] with n hn hn'
    intro i hi
    exact (Classical.choice (hn i hi)).comparisons hn'

end AHT.Size.Graph
