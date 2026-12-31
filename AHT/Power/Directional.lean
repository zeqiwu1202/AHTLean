import AHT.Power.Relative
import AHT.Power.Canonical
import AHT.UpperBound.VectorTail

/-!
# Reduction of the linear power event to unit-direction tails

The same single-direction tail estimate pays for the finite chain and the
terminal vector approximation. The half-net is the one in the common
auxiliary results. No vector-valued tail bound is an extra premise.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace

variable {X Ω E : Type*} [MeasurableSpace Ω] {H : Set (X → ℝ)}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Measure Ω) [IsFiniteMeasure P] (G : Ω → H → E)
  {B : ℝ → ℝ} {a b c r ε F D q u τ : ℝ}

def projection (ω : Ω) (f : H) : E →+ ℝ where
  toFun v := ⟪v,G ω f⟫
  map_zero' := inner_zero_left _
  map_add' _ _ := inner_add_left _ _ _

def UnitTail (B : ℝ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → ∀ v : E, ‖v‖ = 1 →
    P.real {ω | ∃ f, B t < |⟪v,G ω f⟫|} ≤ Real.exp (-t)

theorem rescale (h : UnitTail P G B) (v : E) (t : ℝ) (ht : 1 ≤ t) :
    P.real (fixedBad (projection G) B v t) ≤ Real.exp (-t) := by
  by_cases hv : v = 0
  · subst v
    simp [fixedBad, Real.exp_nonneg]
  have hp := norm_pos_iff.mpr hv
  have hw : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (h t ht _ hw)
  rintro ω ⟨f,hf⟩
  refine ⟨f,?_⟩
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,
    lt_div_iff₀' hp]
  exact hf

variable [FiniteDimensional ℝ E]

def terminalSize (B : ℝ → ℝ) (u : ℝ) (d : ℕ) := 2 * B (u + d * Real.log 5)

theorem vector_remainder (h : UnitTail P G B) (hu : 1 ≤ u)
    (hb : ∀ t, 1 ≤ t → 0 ≤ B t) :
    P.real (vectorBad (projection G) (terminalSize B u (finrank ℝ E))) ≤ Real.exp (-u) := by
  have ht := hu.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5))))
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (AHT.Net.union_bound P G (t := u) (hb _ ht) (h _ ht))
  rintro ω ⟨f,v,hv⟩
  refine ⟨f,lt_of_not_ge fun he => ?_⟩
  exact hv.not_ge ((abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))

variable [MeasurableSpace X]

omit [FiniteDimensional ℝ E] in
theorem Tree.relative_vector (T : Tree H) (μ : H → E)
    (hr : 0 < r) (h1 : r ≤ 1) (hs : ∀ f, ‖μ f‖ ∈ Set.Icc r 1)
    (he : 0 < ε) (her : ε ≤ r/8) (hF : 0 ≤ F) (hl : MomentLipschitz μ F)
    (hD : 0 ≤ D) (hq : 0 < q) (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ j, Real.log (Fintype.card (T.Node j)) ≤ D * eta j ^ (-q))
    (hdir : UnitTail P G (tailBound a b c))
    {κ η : ℝ} (hκ : 0 ≤ κ) (hv : P.real (vectorBad (projection G) κ) ≤ η)
    (hcrit : relativeNumerator a b c (D * (2 * (1+F)) ^ q) q r u ε
      κ ≤ r^2/16) :
    P.real {ω | ∃ f, 1/4 < |⟪μ f,G ω f⟫| / ‖μ f‖^2} ≤
      (Real.log (2/r) / Real.log 2 + 1) * (2*Real.exp (-u) + η) := by
  have hm := T.relative_probability P (projection G) μ hr h1 hs he her hF hl hD hq hu
    ha hb hc hκ ht (rescale P G hdir) hcrit
  refine hm.trans (mul_le_mul_of_nonneg_left (by linarith) ?_)
  have ht' := Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith : 1*r ≤ 2))
  have hd := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Tree.relative_unit (T : Tree H) (μ : H → E)
    (hr : 0 < r) (h1 : r ≤ 1) (hs : ∀ f, ‖μ f‖ ∈ Set.Icc r 1)
    (he : 0 < ε) (her : ε ≤ r/8) (hF : 0 ≤ F) (hl : MomentLipschitz μ F)
    (hD : 0 ≤ D) (hq : 0 < q) (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ j, Real.log (Fintype.card (T.Node j)) ≤ D * eta j ^ (-q))
    (hdir : UnitTail P G (tailBound a b c))
    (hcrit : relativeNumerator a b c (D * (2 * (1+F)) ^ q) q r u ε
      (terminalSize (tailBound a b c) u (finrank ℝ E)) ≤ r^2/16) :
    P.real {ω | ∃ f, 1/4 < |⟪μ f,G ω f⟫| / ‖μ f‖^2} ≤
      (Real.log (2/r) / Real.log 2 + 1) * (3*Real.exp (-u)) := by
  have hκ : 0 ≤ terminalSize (tailBound a b c) u (finrank ℝ E) :=
    mul_nonneg (by norm_num) (tailBound_nonneg ha hb hc
      (hu.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by norm_num))))))
  have hv := vector_remainder P G hdir hu (fun _ => tailBound_nonneg ha hb hc)
  have hm := T.relative_probability P (projection G) μ hr h1 hs he her hF hl hD hq hu
    ha hb hc hκ ht (rescale P G hdir) hcrit
  refine hm.trans (mul_le_mul_of_nonneg_left (by linarith) ?_)
  have ht' := Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith : 1*r ≤ 2))
  have hd := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

variable {S : Type*} [MeasurableSpace S] [Nonempty X] [CompleteSpace E]
  {ν : Measure S} [IsProbabilityMeasure ν] {K : Kernel S ℝ} [IsMarkovKernel K]
  {w : S → E} {x : S → X} {n : ℕ}

/-- Empirical projected score minus its population moment. -/
def empirical (ν : Measure S) (K : Kernel S ℝ) (w : S → E) (x : S → X)
    (τ : ℝ) (Z : Fin n → Ω → S × ℝ) (ω : Ω) (φ : H) :=
  (n:ℝ)⁻¹ • ∑ i, centered ν K w x τ φ.val (Z i ω)

omit [FiniteDimensional ℝ E] in
theorem Tree.quantile_relative (T : Tree H) (hw : Instruments ν w) (h : BoundedDensity K F)
    (hF : 0 ≤ F) (hx : Measurable x) (hH : ∀ φ ∈ H, Measurable φ) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (Z : Fin n → Ω → S × ℝ) (hr : 0 < r) (h1 : r ≤ 1)
    (hs : ∀ φ ∈ H, r ≤ ‖moment ν K w x τ φ‖)
    (he : 0 < ε) (her : ε ≤ r/8) (hD : 0 ≤ D) (hq : 0 < q) (hu : 1 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ j, Real.log (Fintype.card (T.Node j)) ≤ D * eta j ^ (-q))
    (hdir : UnitTail P (empirical (H := H) ν K w x τ Z) (tailBound a b c))
    {κ η : ℝ} (hκ : 0 ≤ κ) (hv : P.real (vectorBad (projection (empirical (H := H) ν K w x τ Z)) κ) ≤ η)
    (hcrit : relativeNumerator a b c (D * (2 * (1+F)) ^ q) q r u ε
      κ ≤ r^2/16) :
    P.real {ω | ∃ φ : H, 1/4 < |⟪moment ν K w x τ φ.val,empirical ν K w x τ Z ω φ⟫| /
      ‖moment ν K w x τ φ.val‖^2} ≤
      (Real.log (2/r) / Real.log 2 + 1) * (2*Real.exp (-u) + η) := by
  exact T.relative_vector P _ (fun φ => moment ν K w x τ φ.val) hr h1
    (fun φ => ⟨hs _ φ.property,hw.moment_norm K hx (hH _ φ.property) hτ⟩)
    he her hF (hw.moment_lipschitz h hF hx hH hτ) hD hq hu ha hb hc ht hdir hκ hv hcrit

end
end AHT.Power
