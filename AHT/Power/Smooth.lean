import AHT.Power.LeaveOneOut
import AHT.UpperBound.VectorTail

/-!
# Finite-sample assembly of the smooth canonical comparison

The conditional direction bound is summed over the omitted observations.
The reduction also accounts for the terminal
indicator event, every increment, and the coarsest level.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

variable {n L : ℕ} {Ω E S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure S} [IsProbabilityMeasure ν]
  {K : Kernel S ℝ} [IsMarkovKernel K] {H : Set (X → ℝ)}
  {w : S → E} {a : S → X} {Z : Fin n → Ω → S × ℝ}
  {τ F G d J b v D q x C u δ : ℝ}

namespace Tree

variable (A : Tree H)

/-- One lower endpoint per nonempty cell, with the corresponding centered score. -/
def nodeScore (L : ℕ) (ν : Measure S) (K : Kernel S ℝ) (w : S → E) (a : S → X)
    (τ : ℝ) (j : A.Node L) :=
  centered ν K w a τ (A.lower L (A.rep L j))

omit [IsProbabilityMeasure ν] [IsMarkovKernel K] [CompleteSpace E] in
theorem nodeScore_meas (hw : Instruments ν w) (ha : Measurable a) (K : Kernel S ℝ)
    (τ : ℝ) (j : A.Node L) : Measurable (A.nodeScore L ν K w a τ j) := by
  have hφ := (A.band L (A.rep L j)).lo_meas
  have hq : Measurable fun z : S × ℝ => quantile τ (A.lower L (A.rep L j) (a z.1)) z.2 := by
    unfold quantile
    exact (Measurable.ite (measurableSet_le measurable_snd (hφ.comp (ha.comp measurable_fst)))
      measurable_const measurable_const).sub measurable_const
  exact (hq.smul (hw.meas.measurable.comp measurable_fst)).sub measurable_const

omit [CompleteSpace E] [IsProbabilityMeasure ν] [IsMarkovKernel K] in
/-- All leave-one-out directions, with the actual lower endpoints. -/
theorem leave_probability (hw : Instruments ν w) (hg : ∀ s, ‖w s‖ ≤ G)
    (ha : Measurable a) (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (ht : ∀ i, ∀ p : E, ‖p‖ = 1 →
      P.real {ω | ∃ f, b < |⟪p,rest (residuals ν K w a τ Z ω (A.lower L f)) i⟫|} ≤ δ) :
    P.real {ω | ∃ i f, G*b < |⟪w (Z i ω).1,
      rest (residuals ν K w a τ Z ω (A.lower L f)) i⟫|} ≤ n*δ := by
  have hw' : Measurable (fun z : S × ℝ => w z.1) := hw.meas.measurable.comp measurable_fst
  have he (i : Fin n) (p : E) (hp : ‖p‖ = 1) :
      P.real {ω | ∃ j, b < |⟪p,omitted Z (A.nodeScore L ν K w a τ) i ω j⟫|} ≤ δ := by
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans (ht i p hp)
    rintro ω ⟨j,hj⟩
    exact ⟨A.rep L j,hj⟩
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (leave_one_out hm hi hw' (A.nodeScore_meas hw ha K τ) (fun _ => hg _) hb hδ he)
  rintro ω ⟨i,f,hf⟩
  refine ⟨i,A.node L f,?_⟩
  have hh := A.lower_eq le_rfl (A.node_rep L (A.node L f))
  simp only [omitted,nodeScore,hh]
  exact hf


/-- Smooth-regime reduction. Here `d = τ(1-τ)√J` in the application. Only
single-pair and fixed-unit-direction probability inequalities are inputs. -/
theorem smooth_probability
    (hw : Instruments ν w) (h : BoundedDensity K F) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (hg : ∀ s, ‖w s‖ ≤ G)
    (ha : Measurable a) (hH : ∀ φ ∈ H, Measurable φ) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) (hn : 0 < n) (hd : 0 < d)
    (hD : 0 ≤ D) (hq : 0 < q) (hx : 0 < x) (hJ : 0 < J) (hC : 0 ≤ C)
    (h1 : edgeCoeff D q x * eta L ^ (-q) ≤ J)
    (h2 : J * (edgeCoeff D q x * eta L ^ (-q)) ≤ n)
    (ht : ∀ i, Real.log (Fintype.card (A.Node i)) ≤ D * eta i ^ (-q))
    (hp : ∀ i < L, ∀ f ∈ A.extended, ∀ g ∈ A.extended, g ≤ f →
      (∀ z, f z - g z ≤ eta i) → ∀ t > 0,
      P.real {ω | C * fourTerms n J (eta i) t <
        |canonical ν K w a τ Z d ω f - canonical ν K w a τ Z d ω g|} ≤ 2 * Real.exp (1-t))
    (hb : 0 ≤ b)
    (hloo : ∀ i, P.real {ω | ∃ f ∈ A.extended, ‖w (Z i ω).1‖ * b <
      |⟪w (Z i ω).1,rest (residuals ν K w a τ Z ω f) i⟫|} ≤ δ)
    (hvec : P.real {ω | ∃ f : A.extended, v < ‖∑ i, residuals ν K w a τ Z ω f.val i‖} ≤ u) :
    P.real (negativeBad (canonical ν K w a τ Z d) H
      (x + 2*C*edgeSum (edgeCoeff D q x) q n L +
        smoothError n G (countThreshold F n L) (G*b) v (F*eta L) / (n*d))) ≤
      Real.exp D * (2*(G+1)^2 / d^2 / x^2) + 2 * Real.exp (-x) +
      (Real.exp (D * eta L ^ (-q) - countRate F * (n * eta L)) + (n*δ + u)) := by
  have hsq (f : H) := hw.canonical_second hg ha (A.band 0 f).lo_meas hτ hm hi hz hn d
  have hend := A.endpoint_rate P (canonical ν K w a τ Z d)
    (V := 2*(G+1)^2/d^2) (by positivity) hD hq hx (by positivity : 0 < (n:ℝ))
    hJ hC h1 h2 ht (fun f => (hsq f).1) (fun f => (hsq f).2) hp
  let B := {ω | ∃ i, ∃ f ∈ A.extended, ‖w (Z i ω).1‖*b < |⟪w (Z i ω).1,rest (residuals ν K w a τ Z ω f) i⟫|}
  have hdir : P.real B ≤ n * δ := by
    let E := fun i => {ω | ∃ f ∈ A.extended, ‖w (Z i ω).1‖ * b <
      |⟪w (Z i ω).1,rest (residuals ν K w a τ Z ω f) i⟫|}
    refine (measureReal_mono (s₂ := ⋃ i, E i) ?_ (measure_ne_top _ _)).trans
      ((measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum
        (fun i _ => hloo i)).trans (by simp)))
    rintro ω ⟨i,hf⟩
    exact Set.mem_iUnion.mpr ⟨i,hf⟩
  let V := {ω | ∃ f : A.extended, v < ‖∑ i, residuals ν K w a τ Z ω f.val i‖}
  have hun := (measureReal_union_le (μ := P) B V).trans (add_le_add hdir hvec)
  refine le_trans (A.terminal_union (ht L) ha hm hi hz h hF _ (B ∪ V) ?_ ?_)
      (add_le_add_right (add_le_add_right hun _) _)
  · refine (measureReal_mono ?_ (measure_ne_top P _)).trans hend
    rintro ω ⟨f,hf⟩
    exact ⟨f,hf.trans_le (neg_le_abs _)⟩
  · intro ω hω f hM
    exact A.smooth_terminal hw h hF ha hτ hG hg hn hd f (hH _ f.property) ω hM
      (mul_nonneg hG hb) (fun i => le_of_not_gt fun hx' => hω (.inl ⟨i,_,A.lower_mem L f,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hg _) hb) hx'⟩))
      (le_of_not_gt fun hx' => hω (.inr ⟨⟨_,A.lower_mem L f⟩,hx'⟩))

end Tree
end
end AHT.Power
