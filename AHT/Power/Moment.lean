import AHT.Power.TerminalBands
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Projected moments in the quantile model

Write the selected normalized instruments as a bounded function `g` of
the state. For every direction its second moment is bounded by the
squared norm of that direction. This form of orthonormality suffices
for the Bessel estimate used in both power lemmas.
-/

namespace AHT.Power

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {X S E : Type*} [MeasurableSpace X] [MeasurableSpace S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {H : Set (X → ℝ)} {ν : Measure S} [IsProbabilityMeasure ν]
  {K : Kernel S ℝ} [IsMarkovKernel K] {F ε τ : ℝ}

def quantile (τ a y : ℝ) : ℝ := (if y ≤ a then 1 else 0) - τ

theorem quantile_bound (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (a y : ℝ) :
    |quantile τ a y| ≤ 1 := by
  unfold quantile
  split <;> exact abs_le.mpr ⟨by linarith [hτ.1,hτ.2],by linarith [hτ.1,hτ.2]⟩

theorem quantile_gap (τ y : ℝ) {a b : ℝ} (hab : a ≤ b) :
    quantile τ b y - quantile τ a y = (Set.Ioc a b).indicator (1 : ℝ → ℝ) y := by
  by_cases ha : y ≤ a
  · simp [quantile,ha,ha.trans hab,not_lt.mpr ha]
  · by_cases hb : y ≤ b
    · simp [quantile,ha,hb,lt_of_not_ge ha]
    · simp [quantile,ha,hb]

omit [IsMarkovKernel K] in
theorem BoundedDensity.quantile_diff (h : BoundedDensity K F) (hF : 0 ≤ F)
    (s : S) (τ : ℝ) {a b : ℝ} (hab : |a-b| ≤ ε) :
    |∫ y, quantile τ a y - quantile τ b y ∂K s| ≤ F * ε := by
  have hε := (abs_nonneg _).trans hab
  rcases le_total b a with hl | hl
  · simp_rw [quantile_gap τ _ hl, integral_indicator_one measurableSet_Ioc,
      abs_of_nonneg measureReal_nonneg]
    exact h.interval hF s hε (abs_sub_le_iff.mp hab).1
  · simp_rw [← neg_sub (quantile τ b _) (quantile τ a _), quantile_gap τ _ hl, integral_neg,
      abs_neg, integral_indicator_one measurableSet_Ioc, abs_of_nonneg measureReal_nonneg]
    exact h.interval hF s hε (abs_sub_le_iff.mp hab).2

omit [MeasurableSpace S] in
theorem Bracket.quantile_remainder (b : Bracket X) (τ : ℝ) (x : S → X)
    {φ : X → ℝ} (hf : b.Contains φ) (z : S × ℝ) :
    quantile τ (φ (x z.1)) z.2 - quantile τ (b.lo (x z.1)) z.2 ∈ Set.Icc 0 (b.hit x z) := by
  rw [quantile_gap τ _ (hf.1 _)]
  constructor
  · exact Set.indicator_nonneg (f := (1 : ℝ → ℝ)) (fun _ _ => zero_le_one) _
  · change _ ≤ (Set.Ioc (b.lo (x z.1)) (b.hi (x z.1))).indicator (1 : ℝ → ℝ) z.2
    apply Set.indicator_le_indicator_of_subset
    · exact Set.Ioc_subset_Ioc le_rfl (hf.2 _)
    · exact fun _ => zero_le_one

/-- Second-moment conditions for the selected normalized instruments. -/
structure Instruments (ν : Measure S) (g : S → E) : Prop where
  meas : StronglyMeasurable g
  bounded : ∃ B, ∀ s, ‖g s‖ ≤ B
  square : ∀ v, Integrable (fun s => ⟪v, g s⟫ ^ 2) ν
  bessel : ∀ v, ∫ s, ⟪v, g s⟫ ^ 2 ∂ν ≤ ‖v‖ ^ 2

variable {g : S → E} {x : S → X}

/-- Vector form of Bessel's inequality after conditioning on the state. -/
theorem Instruments.mean_bound (hg : Instruments ν g) {f : S × ℝ → ℝ}
    (hi : Integrable (fun z => f z • g z.1) (ν ⊗ₘ K))
    (hε : 0 ≤ ε) (hf : ∀ s, |∫ y, f (s,y) ∂K s| ≤ ε) :
    ‖∫ z, f z • g z.1 ∂(ν ⊗ₘ K)‖ ≤ ε := by
  let v := ∫ z, f z • g z.1 ∂(ν ⊗ₘ K)
  have hsq : ‖v‖ ^ 2 = ∫ s, (∫ y, f (s,y) ∂K s) * ⟪v, g s⟫ ∂ν := by
    rw [← real_inner_self_eq_norm_sq]
    have he := integral_inner (𝕜 := ℝ) hi v
    rw [Measure.integral_compProd (hi.const_inner v)] at he
    simp only [real_inner_smul_right, integral_mul_const] at he
    exact he.symm
  have hu : ∫ s, |(∫ y, f (s,y) ∂K s) * ⟪v, g s⟫| ∂ν ≤
      ∫ s, (ε^2 + ⟪v, g s⟫^2) * (1/2) ∂ν := by
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (((integrable_const _).add (hg.square v)).mul_const _) (.of_forall fun s => ?_)
    dsimp only
    rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_right (hf s) (abs_nonneg ⟪v, g s⟫)
    nlinarith [sq_nonneg (ε - |⟪v, g s⟫|), sq_abs ⟪v, g s⟫]
  have hq := (le_abs_self _).trans (abs_integral_le_integral_abs.trans hu)
  rw [← hsq,integral_mul_const,integral_add (integrable_const _) (hg.square v)] at hq
  simp only [integral_const,probReal_univ,one_smul] at hq
  change ‖v‖ ≤ ε
  nlinarith [hg.bessel v,norm_nonneg v]

/-- Selected moment for a candidate function. -/
def moment (ν : Measure S) (K : Kernel S ℝ) (g : S → E) (x : S → X)
    (τ : ℝ) (φ : X → ℝ) : E :=
  ∫ z, quantile τ (φ (x z.1)) z.2 • g z.1 ∂(ν ⊗ₘ K)

omit [CompleteSpace E] in
theorem Instruments.integrable_score (hg : Instruments ν g) (K : Kernel S ℝ)
    [IsMarkovKernel K] (hx : Measurable x) {φ : X → ℝ} (hφ : Measurable φ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun z => quantile τ (φ (x z.1)) z.2 • g z.1) (ν ⊗ₘ K) := by
  obtain ⟨B,hB⟩ := hg.bounded
  have hm : Measurable fun z : S × ℝ => quantile τ (φ (x z.1)) z.2 := by
    unfold quantile
    exact (Measurable.ite (measurableSet_le measurable_snd (hφ.comp (hx.comp measurable_fst)))
      measurable_const measurable_const).sub measurable_const
  refine (integrable_const B).mono'
    (hm.stronglyMeasurable.smul (hg.meas.comp_measurable measurable_fst)).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (quantile_bound hτ _ _)).trans (hB _)

theorem Instruments.moment_norm (hg : Instruments ν g) (K : Kernel S ℝ)
    [IsMarkovKernel K] (hx : Measurable x) {φ : X → ℝ} (hφ : Measurable φ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ‖moment ν K g x τ φ‖ ≤ 1 := by
  refine hg.mean_bound (f := fun z => quantile τ (φ (x z.1)) z.2)
    (hg.integrable_score K hx hφ hτ) zero_le_one (fun s => ?_)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (integrable_const (1 : ℝ)) (.of_forall fun _ => quantile_bound hτ _ _)).trans ?_)
  simp

theorem Instruments.moment_dist (hg : Instruments ν g) (h : BoundedDensity K F)
    (hF : 0 ≤ F) (hx : Measurable x) {φ ψ : X → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hle : ∀ a, |φ a - ψ a| ≤ ε) :
    ‖moment ν K g x τ φ - moment ν K g x τ ψ‖ ≤ F * ε := by
  have h₁ := hg.integrable_score K hx hφ hτ
  have h₂ := hg.integrable_score K hx hψ hτ
  unfold moment
  rw [← integral_sub h₁ h₂]
  simp_rw [← sub_smul]
  refine hg.mean_bound (f := fun z => quantile τ (φ (x z.1)) z.2 -
    quantile τ (ψ (x z.1)) z.2) ?_ (mul_nonneg hF hε) (fun s =>
      h.quantile_diff hF s τ (hle (x s)))
  simp_rw [sub_smul]
  exact h₁.sub h₂

theorem Instruments.moment_lipschitz [Nonempty X] (hg : Instruments ν g)
    (h : BoundedDensity K F) (hF : 0 ≤ F) (hx : Measurable x)
    (hH : ∀ φ ∈ H, Measurable φ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    MomentLipschitz (fun φ : H => moment ν K g x τ φ.val) F := by
  intro φ ψ ε hε
  have hp : 0 ≤ ε := (abs_nonneg _).trans (hε (Classical.arbitrary X))
  exact hg.moment_dist h hF hx (hH _ φ.property) (hH _ ψ.property) hτ hp hε

end
end AHT.Power
