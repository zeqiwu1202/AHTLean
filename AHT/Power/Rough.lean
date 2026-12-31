import AHT.Power.Blocks

/-!
# Finite-sample assembly of the rough canonical comparison

A single-endpoint tail, a full-class vector tail and a directional
tail for short score increments suffice for the rough case.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory Module Blocks
open scoped RealInnerProductSpace

variable {n L J : ℕ} {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure S} [IsProbabilityMeasure ν]
  {K : Kernel S ℝ} [IsMarkovKernel K] {H : Set (X → ℝ)}
  {w : S → Vec J} {a : S → X} {Z : Fin n → Ω → S × ℝ}
  {τ F G d b v D q t s C u : ℝ} (A : Tree H)

theorem Tree.rough_probability
    (hw : Instruments ν w) (h : BoundedDensity K F) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (hg : ∀ r, ‖w r‖ ≤ G)
    (ha : Measurable a) (hH : ∀ φ ∈ H, Measurable φ) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) (hn : 0 < n) (hd : 0 < d)
    (hJ : 0 < J) (ht : Real.log (Fintype.card (A.Node L)) ≤ D * eta L ^ (-q))
    (hp : ∀ f, P.real {ω | C * fourTerms n J 1 t <
      |canonical ν K w a τ Z d ω (A.lower L f)|} ≤ 2 * Real.exp (1-t))
    (hb : 0 ≤ b)
    (hgap : ∀ p : Vec J, ‖p‖ = 1 →
      P.real {ω | ∃ f : H, b < |⟪p,∑ i, (residuals ν K w a τ Z ω f.val i -
        residuals ν K w a τ Z ω (A.lower L f) i)⟫|} ≤ Real.exp (-s))
    (hv : 0 ≤ v)
    (hfull : P.real {ω | ∃ f : A.extended, v < ‖∑ i, residuals ν K w a τ Z ω f.val i‖} ≤
      Real.exp (-u)) :
    P.real (absoluteBad (canonical ν K w a τ Z d) H
      (C * fourTerms n J 1 t + roughError n G (countThreshold F n L)
        (2*v) (Real.sqrt (Blocks.width J)*(2*b)) (F*eta L) / (n*d))) ≤
      Real.exp (D * eta L ^ (-q) - (t-2)) + (Real.exp (D * eta L ^ (-q) - countRate F * (n * eta L)) +
        (Blocks.width J * Real.exp (Blocks.width J * Real.log 5 - s) + Real.exp (-u))) := by
  let U := canonical ν K w a τ Z d
  let W := fun ω g => -|U ω g|
  have he (f : H) : P.real {ω | C * fourTerms n J 1 t < -W ω (A.lower L f)} ≤
      Real.exp (-(t-2)) := by
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans ((hp f).trans ?_)
    · intro ω hω
      simpa only [W,neg_neg] using hω
    · rw [show -(t-2) = 1 + (1-t) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  let Y := fun ω (f : H) => ∑ i, (residuals ν K w a τ Z ω f.val i -
        residuals ν K w a τ Z ω (A.lower L f) i)
  let R := fun ω (f : A.extended) => ∑ i, residuals ν K w a τ Z ω f.val i
  let V := {ω | ∃ f, Real.sqrt (Blocks.width J)*(2*b) < ‖Y ω f‖} ∪ {ω | ∃ f, v < ‖R ω f‖}
  have hV := (measureReal_union_le _ _).trans
    (add_le_add (Blocks.probability P Y hJ hb hgap) hfull)
  have eq (a : ℝ) : absoluteBad U H a = negativeBad W H a := by
    simp only [absoluteBad,negativeBad,W,neg_neg]
  rw [eq]
  refine le_trans (A.terminal_union ht ha hm hi hz h hF W V
    (A.endpoint_one_sided W ht he) ?_) (add_le_add_right (add_le_add_right hV _) _)
  intro ω hω f hM
  have ht' (g : A.extended) : ‖R ω g‖ ≤ v := le_of_not_gt fun hx => hω (.inr ⟨g,hx⟩)
  change -|U ω (A.lower L f)| - -|U ω f.val| ≤ _
  rw [neg_sub_neg,← abs_neg (U ω f.val),abs_neg]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_sub_comm]
  refine A.rough_terminal hw h hF ha hτ hG hg hn hd f (hH _ f.property) ω hM
    (by positivity) ?_ (le_of_not_gt fun hx => hω (.inl ⟨f,hx⟩))
  exact (add_le_add (ht' ⟨f.val,Or.inl f.property⟩)
    (ht' ⟨_,A.lower_mem L f⟩)).trans (by linarith)

end
end AHT.Power
