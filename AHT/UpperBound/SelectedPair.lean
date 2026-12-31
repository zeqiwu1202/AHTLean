import AHT.RES.Critical
import AHT.Power.Family

/-! Lemma B.13, using the actual conditional moment experiment. The sieve
may vary with n. All constants in the quantitative conclusions are
independent of the separation multiplier M. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace AHT
open Power RES

variable {P I X W Z : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace W]
    {D : Design I X W Z} {law : P → ProbabilityMeasure Z} {H : Classes I}
    {S : RES.Scan P} {G : RES.Family S (fun p => (law p : Measure Z))}
    {C B c C₁ b₀ α L : ℝ} {b : ℕ} {s : Smoothness}

def selectedNorm (T : BasisData D G (S.chosen s) C)
    (F : ∀ p, D.ConditionalDensity (law p : Measure Z) B)
    (n : ℕ) (p : P) (i : I) :=
  ‖projected (F p) (rowInstrument (G.pop n p (S.chosen s n)).A (T.b n p)) (D.eval i)‖

structure PairResult (T : BasisData D G (S.chosen s) C)
    (F : ∀ p, D.ConditionalDensity (law p : Measure Z) B)
    (H : Classes I) (U : ℕ → Set I) (b : ℕ) (c C₁ b₀ α : ℝ) : Prop where
  grid : ∀ᶠ n in atTop, S.Selection s b n
  signal : ∀ᶠ n in atTop, ∀ (M : ℝ) p, p ∈ (experiment D H law).alternative (M * s.δ n / c) →
    (M - C₁*b₀^(-s.w))*s.δ n ≤ sInf (selectedNorm T F n p '' U n)
  critical : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, (Empirical.iid (law p : Measure Z) n).real
    {z | G.MatrixEvent b n p z ∧ S.chosen s n ∈ S.slots n (G.observed n p z) ∧
      S.critical α n (S.chosen s n) (G.observed n p z) ≤ 8*Size.scale n}ᶜ ≤ ε
  scale : ∀ᶠ n in atTop, (1/2) * s.signal n ≤ (n:ℝ)*s.δ n^2 / √(S.dimension s n : ℝ) ∧
    (n:ℝ)*s.δ n^2 / √(S.dimension s n : ℝ) ≤ s.signal n ∧
    √(log (log (n:ℝ))) ≤ s.signal n
  small : ∀ u : ℝ,
    Tendsto (fun n => (S.dimension s n:ℝ)^(S.a+1) * log (n:ℝ)^u / √(n:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (S.dimension s n:ℝ)^2 * log (n:ℝ)^u / n) atTop (𝓝 0)

theorem power_selected_pair (T : BasisData D G (S.chosen s) C)
    (F : ∀ p, D.ConditionalDensity (law p : Measure Z) B)
    (hw : 3/4 + S.a < s.w) (hc : 0 < c) (hC : 0 ≤ C) (h₁ : 0 ≤ C₁) (hb : 0 < b₀)
    (hr : ∀ n, b₀ * S.J n (S.chosen s n) ≤ G.retained (S.J n (S.chosen s n)))
    (ha : T.approximates H c C₁ s.w) (hbuf : S.Adequate b) (ht : G.TroppInput)
    (tails : Size.Tails L) (hα : 0 < α) (hα' : α < 1)
    (U : ℕ → Set I) (hu : ∀ n, (U n).Nonempty) (hsub : ∀ n, U n ⊆ H.restricted) :
    PairResult T F H U b c C₁ b₀ α := by
  refine ⟨S.selection_of_law s b hw, ?_,
    fun _ hε => G.selected_critical hbuf ht s hw hα hα' tails hε,
    S.selected_signal s hw, S.selected_small s hw⟩
  filter_upwards [S.dimension_bounds s hw,eventually_gt_atTop 0] with n hj hn
  intro M p halt
  apply le_csInf ((hu n).image _)
  rintro _ ⟨i,hi,rfl⟩
  exact (T.geometry hr ha n p).signal (F p) hC S.hD.le h₁ hc hb (s.positive hn)
    s.wpos hj.1 halt (hsub n hi)

end AHT
