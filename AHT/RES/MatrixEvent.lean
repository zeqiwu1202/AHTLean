import AHT.RES.Family

/-! Lemma B.4. A common high-probability event for all three conclusions. -/
noncomputable section
open Filter Real MeasureTheory AHT.Covariance AHT.Spectral
namespace AHT.RES.Family
variable {P Z : Type*} [MeasurableSpace Z] {S : Scan P} {μ : P → Measure Z}
    (G : Family S μ)

structure MatrixEvent (b n : ℕ) (p : P) (z : Fin n → Z) : Prop where
  primitive : ∀ i ≤ S.plus n p, z ∈ G.primitive n p i
  normalized : ∀ i ≤ S.plus n p,
    √((n : ℝ) / ((S.J n i : ℝ) * log (S.J n i : ℝ))) * (G.dict n p i).totalError z ≤
      4 * factor G.D
  relative : ∀ i ≤ S.plus n p,
    |G.observed n p z i - S.σ p (S.J n i)| ≤ 10 * factor G.D * S.noise n i
  scan : S.Localized b n p (G.observed n p z)
  aligned : ∀ i ≤ S.plus n p,
    (G.sample n p i z).Aligned (G.alignmentConstant * S.amplified n i)

variable [∀ p, IsProbabilityMeasure (μ p)]

theorem matrix_event_of_primitive {b : ℕ} (hb : S.Adequate b) :
    ∀ᶠ n in atTop, ∀ p z, (∀ i ≤ S.plus n p, z ∈ G.primitive n p i) →
      G.MatrixEvent b n p z := by
  have hp := factor_pos G.pos
  filter_upwards [S.small G.pos, eventually_gt_atTop 0,
    (start_top S.hd S.e).eventually (eventually_gt_atTop 1),
    hb.localization (by positivity : 0 < 10 * factor G.D)] with n hs hn hmin hloc
  intro p z hz
  have ht := fun i hi => G.fixed_pair (hs p i hi) (hz i hi)
  refine ⟨hz, ?_,fun i hi => (ht i hi).1,hloc p _ (fun i hi => (ht i hi).1),
    fun i hi => (ht i hi).2⟩
  intro i hi
  exact (G.dict n p i).normalized hn (hmin.trans_le (Nat.cast_le.mpr (S.Jmin n i))) z (hz i hi)

theorem augmented_matrix_res_projector (ht : G.TroppInput) {b : ℕ} (hb : S.Adequate b)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real {z | G.MatrixEvent b n p z}ᶜ ≤ ε := by
  filter_upwards [G.primitive_uniform ht he, G.matrix_event_of_primitive hb] with n h hn
  exact fun p => (measureReal_mono (Set.compl_subset_compl.mpr
    (show {z | ∀ i ≤ S.plus n p, z ∈ G.primitive n p i} ⊆ {z | G.MatrixEvent b n p z}
      from fun z hz => hn p z hz))).trans (h p)

end AHT.RES.Family
