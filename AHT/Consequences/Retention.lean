import AHT.Raw.Test

/-! # A uniform fraction of the original instrument functions is retained -/

namespace AHT.Raw.PopulationData
noncomputable section

open MeasureTheory ContinuousLinearMap Spectral RES
open scoped RealInnerProductSpace

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
    {U : System S X W} (G : PopulationData U D law)

def selectedInstruments (n : ℕ) (p : P) (i : ℕ) (w : W) :=
  analysisMap (G.pair n p i).A ((G.pair n p i).k.N (U.b (S.k n i) w))

theorem prefix_combination (n : ℕ) (p : P) (i : ℕ)
    (x : Space (U.r (S.J n i))) :
    ∃ a : Space (S.J n i), ∀ w,
      ⟪a,G.selectedInstruments n p i w⟫ = ⟪x,U.b (U.r (S.J n i)) w⟫ := by
  let t := G.scale n p i
  let g := G.pair n p i
  let B := g.population.B
  have hB : 0 < minStretch ((analysisMap g.V).comp (synth B)) := S.hc.trans_le g.guided
  have ha : g.A (analysisMap g.A (B (t.P x))) = B (t.P x) := Power.retained_of_selected g.chosen hB (t.P x)
  refine ⟨analysisMap g.A (B (t.P x)),fun w => ?_⟩
  change ⟪_,adjoint (synth g.A) (g.k.N (U.b (S.k n i) w))⟫ = _
  rw [adjoint_inner_right]
  change ⟪g.A (analysisMap g.A (B (t.P x))),_⟫ = _
  rw [ha]
  change ⟪synth B (t.P x),_⟫ = _
  rw [← adjoint_inner_right]
  change ⟪t.P x,analysisMap g.population.B _⟫ = _
  rw [g.kept_eq,U.first_eq]
  change ⟪t.P x,t.N _⟫ = _
  rw [← adjoint_inner_left _ _ (t.P x),t.Nsymm,t.cancel' t.regular]

theorem retained_fraction {H : Classes I} {T : ℕ → Set I} {s : Smoothness}
    (h : Conditions G H T s) (n : ℕ) (p : P) (i : ℕ) :
    0 < h.b / S.D ∧ h.b / S.D * S.k n i ≤ U.r (S.J n i) ∧
    ∀ j : Fin (U.r (S.J n i)), ∃ a : Space (S.J n i), ∀ w,
      ⟪a,G.selectedInstruments n p i w⟫ =
        U.b (S.k n i) w (Fin.castLE ((U.le n i).trans (S.more n i)).le j) := by
  refine ⟨div_pos h.hb S.hD,?_,?_⟩
  · have hk : (S.k n i:ℝ) ≤ S.D * S.J n i := S.size _ (S.Jpos n i)
    refine (mul_le_mul_of_nonneg_left hk (div_pos h.hb S.hD).le).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ S.hD.ne']
    exact h.retained n i
  · intro j
    obtain ⟨a,ha⟩ := G.prefix_combination n p i (EuclideanSpace.single j 1)
    refine ⟨a,fun w => ?_⟩
    rw [ha,EuclideanSpace.inner_single_left,U.nested]
    simp

end
end AHT.Raw.PopulationData
