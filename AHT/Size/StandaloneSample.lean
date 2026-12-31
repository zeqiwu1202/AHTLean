import AHT.Size.PrimitiveSize
import AHT.RES.Critical

/-! Observable statistics and their common extension. Uniformity
includes every true candidate for every law, without uniqueness. -/
open MeasureTheory ProbabilityTheory Real Filter ContinuousLinearMap Finset
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

/-- Exact equality of outer probabilities for arbitrary cylinder
events. This avoids a measurability premise on empirical alignments. -/
theorem cylinder (P : Measure Z) [IsProbabilityMeasure P] {n : ℕ}
    (E : Set (Fin n → Z)) :
    (extension P n).real (original ⁻¹' E) = (Empirical.iid P n).real E := by
  let T := MeasurableEquiv.arrowProdEquivProdArrow Z ℝ (Fin n)
  have ht : MeasurePreserving T (extension P n)
      ((Empirical.iid P n).prod (Empirical.iid uniform n)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => P) (fun _ => uniform)
  have he : original ⁻¹' E = T ⁻¹' (E ×ˢ Set.univ) := by
    ext x
    exact ⟨fun h => ⟨h,Set.mem_univ _⟩,fun h => h.1⟩
  rw [he,Measure.real,← MeasurableEquiv.map_apply,ht.map_eq,Measure.prod_prod,
    measure_univ,mul_one]
  rfl

def fixedStat (n : ℕ) (p : ι) (i : ℕ) (h : H) (x : Fin n → Z) :=
  let V := fun k => Λ G n p i x (obs D (U.z n p i) h (x k))
  (∑ k, ∑ l ∈ univ.erase k, ⟪V k,V l⟫) / n / (weight D.τ * √(S.J n i : ℝ))

def oracleStat (n : ℕ) (p : ι) (i : ℕ) (h : H) (x : Fin n → Z) :=
  let V := fun k => analysisMap (G.pop n p i).A (obs D (U.z n p i) h (x k))
  (∑ k, ∑ l ∈ univ.erase k, ⟪V k,V l⟫) / n / (weight D.τ * √(S.J n i : ℝ))

def starStat (n : ℕ) (p : ι) (i : ℕ) :=
  auxiliary D (analysisMap (G.pop n p i).A ∘ U.z n p i)
    (U.comparator n p) (U.row 0 n p).success (√(S.J n i : ℝ)) (n := n)

theorem fixed_eq (n : ℕ) (p : ι) (i : ℕ) (h : H) (ω : Space Z n) :
    stat D (U.z n p i) h (rotated G n p i (original ω)) (√(S.J n i : ℝ)) ω =
      U.fixedStat n p i h (original ω) := by
  simp only [fixedStat,stat,observed,rotated_apply,LinearIsometryEquiv.inner_map_map]
  rfl

theorem oracle_meas (n : ℕ) (p : ι) (i : ℕ) (h : H) :
    Measurable (U.oracleStat n p i h) := by
  let A := analysisMap (G.pop n p i).A
  let v (x : Fin n → Z) (k : Fin n) := (D.w (x k),hit D h (x k))
  have hv : Measurable v := measurable_pi_lambda _ fun k =>
    (D.w_meas.comp (measurable_pi_apply k)).prodMk
      ((hit_meas D h).comp (measurable_pi_apply k))
  have he : U.oracleStat n p i h = statistic (A ∘ U.z n p i) D.τ (√(S.J n i : ℝ)) ∘ v := by
    funext x
    exact statistic_eq D (U.z n p i) A h _ (fun k => (x k,0))
  rw [he]
  exact (statistic_meas (A.continuous.measurable.comp (U.meas n p i)) _ _).comp hv

/-- The same success probability kernel works simultaneously for all
true h, even though its construction uses a single witness U.h. -/
theorem star_law (n : ℕ) (p : ι) (i : ℕ) {h : H} (hh : D.moment (μ p) h = 0) :
    IdentDistrib (U.starStat n p i) (U.oracleStat n p i h)
      (extension (μ p) n) (Empirical.iid (μ p) n) := by
  have hp : Conditional (μ p) D.w (hit D (U.comparator n p)) (U.row 0 n p).success :=
    (Classical.choose_spec (extend_design D (μ p) (U.h p) (U.comparator n p) (U.null p))).1
  let A := analysisMap (G.pop n p i).A
  have ht : D.τ ∈ Set.Icc (0:ℝ) 1 := ⟨D.level.1.le,D.level.2.le⟩
  have he := (hp.sample_law ht (conditional_null D (μ p) h hh) n).comp
    (statistic_meas (A.continuous.measurable.comp (U.meas n p i)) D.τ (√(S.J n i : ℝ)))
  have hl : IdentDistrib (U.starStat n p i) (U.oracleStat n p i h ∘ original)
      (extension (μ p) n) (extension (μ p) n) := by
    have hr : U.oracleStat n p i h ∘ original =
        statistic (A ∘ U.z n p i) D.τ (√(S.J n i : ℝ)) ∘
          (fun z : Space Z n => fun k => (D.w (z k).1,hit D h (z k).1)) :=
      funext (statistic_eq D (U.z n p i) A h _)
    rw [hr]
    exact he
  refine ⟨hl.aemeasurable_fst,(U.oracle_meas _ _ _ _).aemeasurable,?_⟩
  rw [hl.map_eq,← Measure.map_map (U.oracle_meas _ _ _ _) (preserve (μ p) n).measurable,
    (preserve (μ p) n).map_eq]
  rfl

end AHT.Size.NullData
