import AHT.Power.Bernoulli
import AHT.Power.ChainProbability
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Uniform terminal bracket count

The state `S` stores the regressors and instruments. The outcome is drawn
from a Markov kernel given that state. A bounded conditional density bounds
the mean of each bracket indicator. Independence is needed only across
observations, never across brackets.
-/

namespace AHT.Power

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X S Ω : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Ω]
  {H : Set (X → ℝ)} {ν : Measure S} [IsProbabilityMeasure ν] {P : Measure Ω}
  [IsProbabilityMeasure P] {K : Kernel S ℝ} [IsMarkovKernel K] {F ε D q : ℝ}

/-- Conditional densities may be specified up to null sets on each fiber. -/
def BoundedDensity (K : Kernel S ℝ) (F : ℝ) : Prop :=
  ∀ s, ∃ f : ℝ → ℝ≥0∞, K s = volume.withDensity f ∧
    ∀ᵐ y ∂volume, f y ≤ ENNReal.ofReal F

omit [IsMarkovKernel K] in
theorem BoundedDensity.interval (h : BoundedDensity K F) (hF : 0 ≤ F)
    (s : S) {a b : ℝ} (hε : 0 ≤ ε) (hab : b - a ≤ ε) :
    (K s).real (Set.Ioc a b) ≤ F * ε := by
  obtain ⟨f,hk,hf⟩ := h s
  have hle : K s ≤ ENNReal.ofReal F • (volume : Measure ℝ) := by
    rw [hk, ← withDensity_const]
    exact withDensity_mono hf
  have had := hle (Set.Ioc a b)
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Ioc] at had
  have hc := had.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hab) _)
  exact (ENNReal.toReal_mono (by finiteness) hc).trans (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF, ENNReal.toReal_ofReal hε])

namespace Bracket

variable (b : Bracket X) (x : S → X)

def hit : S × ℝ → ℝ :=
  {z : S × ℝ | b.lo (x z.1) < z.2 ∧ z.2 ≤ b.hi (x z.1)}.indicator 1

theorem hit_meas (hx : Measurable x) : Measurable (b.hit x) :=
  measurable_const.indicator
    ((measurableSet_lt (b.lo_meas.comp (hx.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd (b.hi_meas.comp (hx.comp measurable_fst))))

omit [MeasurableSpace S] in
theorem hit_bool (z : S × ℝ) : b.hit x z = 0 ∨ b.hit x z = 1 := by
  unfold hit
  by_cases hz : b.lo (x z.1) < z.2 ∧ z.2 ≤ b.hi (x z.1) <;> simp [hz]

theorem hit_exp (hx : Measurable x) (h : BoundedDensity K F) (hF : 0 ≤ F)
    (hε : 0 ≤ ε) (hb : b.Narrow ε) :
    ∫ z, b.hit x z ∂(ν ⊗ₘ K) ≤ F * ε := by
  have hi : Integrable (b.hit x) (ν ⊗ₘ K) := by
    refine (integrable_const (1 : ℝ)).mono' (b.hit_meas x hx).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rcases b.hit_bool x z with hz | hz <;> simp [hz]
  have hi' := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
  have hn (z : S × ℝ) : ‖b.hit x z‖ = b.hit x z := by
    rcases b.hit_bool x z with hz | hz <;> simp [hz]
  simp only [hn] at hi'
  rw [Measure.integral_compProd hi]
  refine (integral_mono hi' (integrable_const (F*ε)) ?_).trans (by simp)
  intro s
  change ∫ y, (Set.Ioc (b.lo (x s)) (b.hi (x s))).indicator (1 : ℝ → ℝ) y ∂K s ≤ F * ε
  rw [integral_indicator_one measurableSet_Ioc]
  exact h.interval hF s hε (hb _)

end Bracket

variable {n : ℕ} (x : S → X) (Z : Fin n → Ω → S × ℝ)

def countRate (F : ℝ) := (2*(F+1/3))⁻¹

theorem countRate_pos (hF : 0 ≤ F) : 0 < countRate F := by
  unfold countRate; positivity

theorem one_band (b : Bracket X) (hx : Measurable x)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K)
    (h : BoundedDensity K F) (hF : 0 ≤ F) (hε : 0 < ε) (hb : b.Narrow ε) :
    P.real {ω | (F+1) * n * ε < ∑ i, b.hit x (Z i ω)} ≤
      Real.exp (-(countRate F * (n * ε))) := by
  have hc := b.hit_meas x hx
  let p := ∫ z, (b.hit x z)^2 ∂(ν ⊗ₘ K)
  have hp : 0 ≤ p := integral_nonneg fun _ => sq_nonneg _
  have heq : p = ∫ z, b.hit x z ∂(ν ⊗ₘ K) := by
    apply integral_congr_ae
    filter_upwards with z
    rcases b.hit_bool x z with e|e <;> simp [e]
  have hu := heq.le.trans (b.hit_exp x hx h hF hε.le hb)
  have he (i : Fin n) : ∫ ω, b.hit x (Z i ω) ∂P = p := by
    rw [← integral_map (hm i).aemeasurable hc.aestronglyMeasurable, hz i, heq]
  have ht := bernoulli_upper (fun i => hc.comp (hm i)) (fun i ω => b.hit_bool x (Z i ω))
    (hi.comp (fun _ => b.hit x) (fun _ => hc)) he hp hε
  refine (measureReal_mono (μ := P) ?_).trans (ht.trans (Real.exp_le_exp.mpr ?_))
  · intro ω hω
    exact le_trans (show (n:ℝ)*(p+ε) ≤ (F+1)*n*ε by
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]) (le_of_lt hω)
  · unfold countRate
    rw [neg_div,neg_le_neg_iff,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)*ε by positivity)]

/-- The terminal-band event in B.16 Step 2.2, with explicit constants. -/
theorem Tree.terminal_band (T : Tree H) (k : ℕ)
    (hc : Real.log (Fintype.card (T.Node k)) ≤ D * eta k ^ (-q))
    (hx : Measurable x) (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) (h : BoundedDensity K F) (hF : 0 ≤ F) :
    P.real {ω | ∃ f, (F+1) * n * eta k <
      ∑ i, (T.band k f).hit x (Z i ω)} ≤ Real.exp (D * eta k ^ (-q) - countRate F * (n * eta k)) := by
  let A := fun t : T.Node k => {ω | (F+1) * n * eta k <
    ∑ i, (T.band k (T.rep k t)).hit x (Z i ω)}
  refine le_trans (measureReal_mono ?_) (entropy_union P A hc
    (fun t => one_band x Z _ hx hm hi hz h hF (eta_pos k) (T.width k (T.rep k t))))
  rintro ω ⟨f,hf⟩
  apply Set.mem_iUnion.mpr
  refine ⟨T.node k f, ?_⟩
  simpa only [A, Set.mem_setOf_eq, T.band_eq (T.node_rep k (T.node k f))] using hf

end
end AHT.Power
