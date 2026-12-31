import AHT.Consequences.NPIVTest

/-! # Mean residual specialization for the RES scan -/

namespace AHT.Consequences.NPIV
noncomputable section

open MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {n : ℕ}
    {H : Type*} (Y : Ω → Fin n → ℝ) (x : Ω → Fin n → X)

def residual (φ : H → X → ℝ) (ω : Ω) (h : H) (j : Fin n) :=
  Y ω j - φ h (x ω j)

theorem residual_measurable [MeasurableSpace H] (hY : Measurable Y) (hx : Measurable x)
    {φ : H → X → ℝ} (hm : Measurable (Function.uncurry φ)) :
    Measurable (Function.uncurry (residual Y x φ)) :=
  measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply j).comp (hY.comp measurable_fst)).sub
      (hm.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp (hx.comp measurable_fst))))

omit [MeasurableSpace Ω] [MeasurableSpace X] in
theorem residual_continuous [TopologicalSpace H] {φ : H → X → ℝ}
    (hc : ∀ t, Continuous (fun h => φ h t)) (ω : Ω) :
    Continuous (residual Y x φ ω) :=
  continuous_pi fun _ => continuous_const.sub (hc _)

theorem mean_test {P : Type} (S : RES.Scan P) {T : ℕ → Type*}
    [∀ i, MetricSpace (T i)] [∀ i, CompactSpace (T i)] [∀ i, Nonempty (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    (hY : Measurable Y) (hx : Measurable x)
    (f : Ω → ℕ → ℝ) (hf : ∀ i, Measurable (fun ω => f ω i))
    (φ : ∀ i, T i → X → ℝ) (hm : ∀ i, Measurable (Function.uncurry (φ i)))
    (hc : ∀ i t, Continuous (fun h => φ i h t))
    (z : ∀ i, Ω → Fin n → RES.Space (S.J n i)) (hz : ∀ i, Measurable (z i)) (α : ℝ) :
    ∃ h : ∀ i, Ω → T i, (∀ i, Measurable (h i)) ∧
      (∀ i ω g, fitCriterion (scored (residual Y x (φ i)) (z i) ω (h i ω)) ≤
        fitCriterion (scored (residual Y x (φ i)) (z i) ω g)) ∧
      let v := fun i ω => scored (residual Y x (φ i)) (z i) ω (h i ω)
      MeasurableSet (domain S f v) ∧
        ∃ A : Test (domain S f v), A.binary ∧ ∀ ω, A.reject ω = 1 ↔ ω ∈ rejection S f v α := by
  obtain ⟨h,hh,hmin,hd,hs⟩ := adaptive S f hf (fun i => residual Y x (φ i))
    (fun i => residual_measurable Y x hY hx (hm i))
    (fun i => residual_continuous Y x (hc i)) z hz α
  refine ⟨h,hh,hmin,hd,Test.event _ hs,Test.event_binary _ hs,fun ω => ?_⟩
  simp [Test.event,Set.indicator]

end
end AHT.Consequences.NPIV
