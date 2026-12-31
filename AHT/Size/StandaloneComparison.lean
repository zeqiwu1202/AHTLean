import AHT.Size.StandaloneChernoff
import AHT.Size.PrimitiveSize

/-! Lemma B.11 along arbitrary triangular arrays. The comparison does
not need the marginal normal or de Jong comparisons of B.12. -/

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
noncomputable section
namespace AHT.Size.Scan
open RES

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {m : ℕ} {p : ℕ → ι} {R : ∀ n, Row H X W Z n}

theorem reference_growth (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) :
    (reference S m p).Growth := by
  refine ⟨S.plus_top p, ⟨1 / log 2, div_pos one_pos (log_pos (by norm_num)), ?_⟩,
    ⟨prefactor S.d S.e / 4, div_pos (prefactor_pos ..) (by norm_num), ?_⟩, ?_⟩
  · filter_upwards [S.order] with n hn using (hn (p n)).2.2
  · filter_upwards [start_order S.hd S.e] with n hn
    intro i _
    rw [rank]
    exact hn.1.trans (Nat.cast_le.mpr (S.Jmin n i))
  refine Eventually.of_forall fun n i _ => GammaLaw.laurent_massart (root_pos S n i) ?_ ?_
  · rw [sq_sqrt (Nat.cast_nonneg _)]
    intro x hx
    haveI := GammaLaw.probability (root_pos S n i)
    refine le_trans ?_ (GammaLaw.concentration _ (S.Jpos n i) x hx).1
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change _ < z - _ at hz
    exact hz.le
  · rw [sq_sqrt (Nat.cast_nonneg _)]
    have h := (GammaLaw.concentration _ (S.Jpos n i) 1 one_pos).2
    rw [mul_one] at h
    haveI := GammaLaw.probability (root_pos S n i)
    refine le_trans ?_ h
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change z ≤ _ at hz
    change z - _ ≤ _
    linarith

theorem Model.comparison (h : Model S m p R) {δ : ℝ} (hd : 0 < δ) :
    let g := reference S m p
    let E := fun n => (R n).experiment g
    Tendsto (fun n => (E n).P.real ((E n).excess g n (δ * shift n))) atTop (𝓝 0) := by
  have hg := reference_growth S m p
  obtain ⟨⟨B,_,_,_,ha⟩, hm | ⟨_,_,_,_,hs,he,hb⟩⟩ := h
  · exact DiagonalRate.restricted_fit hg (ha.bounds hg) (ha.diagonal (Array.from_median hm)) hd
  · obtain ⟨A,hA,ht⟩ := thresholds he hs.qlo B
    have h' := enlarged ha (failures_small ha hs hA.le ht)
    exact DiagonalRate.restricted_fit hg (h'.bounds hg)
      (h'.diagonal (h'.from_empirical (empirical ha hs hb A))) hd

end AHT.Size.Scan
