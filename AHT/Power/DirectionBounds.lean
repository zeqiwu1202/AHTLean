import AHT.Power.Expanded

/-!
# Direction bounds for the full sample, deleted observations and localized gaps
-/

namespace AHT.Power
noncomputable section
open MeasureTheory ProbabilityTheory Blocks Empirical Real
open scoped RealInnerProductSpace

universe u
variable {I X W : Type*} {Z : Type u}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} {B C K q t : ℝ}
  {S : Set I} {n J : ℕ} {A : Tree (D.eval '' S)} {Q : W → Vec J}

def fullBudget (K q C : ℝ) (n J : ℕ) (t : ℝ) :=
  thresholdConstant K q C * (Net.fluctuation n J t + scalarRate q n J) * n

def gapBudget (K q C : ℝ) (n J : ℕ) (V t : ℝ) :=
  4*meanCost K q C J n + √(2*t*n*V) + 16*(C*√J)*t

structure Data (μ : Measure Z) (A : Tree (D.eval '' S))
    (Q : W → Vec J) (C K q : ℝ) : Prop where
  hC : 1 ≤ C
  hk : 0 < K
  hj : 0 < J
  hs : S.Nonempty
  hpm : PointwiseMeasurable (D.score '' S)
  hm : StronglyMeasurable Q
  hg : ∀ w, ‖Q w‖ ≤ C*√J
  hv : ∀ v, (∫ z, ⟪v,Q (D.w z)⟫^2 ∂μ) = ‖v‖^2
  bo : Bousquet Z ℕ
  cells : ∀ r : Z → ℝ, Measurable[D.info] r → CellBound (expanded D) μ A.extended r K q

namespace Data

variable (h : Data μ A Q C K q)
include h

theorem hJ : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J from h.hj)

theorem hG : 0 ≤ C*√J := mul_nonneg (zero_le_one.trans h.hC) (sqrt_nonneg _)

theorem hne : A.extended.Nonempty :=
  (h.hs.image D.eval).mono Set.subset_union_left

theorem weight {v : Vec J} (hv : ‖v‖ = 1) :
    Measurable (instrumentWeight D Q v) ∧ (∀ z, |instrumentWeight D Q v z| ≤ C*√J) ∧
    (∫ z, (instrumentWeight D Q v z)^2 ∂μ) = 1 ∧
    CellBound (expanded D) μ A.extended (instrumentWeight D Q v) K q := by
  have hm : StronglyMeasurable[D.info] (fun z => Q (D.w z)) :=
    h.hm.comp_measurable (Measurable.of_comap_le le_rfl)
  have hr : Measurable[D.info] (instrumentWeight D Q v) :=
    (stronglyMeasurable_const.inner hm).measurable
  refine ⟨hr.mono D.info_le le_rfl,?_,?_,h.cells _ hr⟩
  · intro z
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv,one_mul]
    exact h.hg _
  · unfold instrumentWeight
    rw [h.hv,hv,one_pow]

theorem full_nonneg (hn : 0 < n) (ht : 0 ≤ t) : 0 ≤ fullBudget K q C n J t := by
  have h₁ := scalarRate_nonneg q hn J
  have h₂ := thresholdConstant_pos h.hk h.hC q
  unfold fullBudget Net.fluctuation
  positivity

theorem gap_nonneg (hn : 0 < n) (V t : ℝ) (ht : 0 ≤ t) :
    0 ≤ gapBudget K q C n J V t := by
  have h₁ := scalarRate_nonneg q hn J
  have h₂ := thresholdConstant_pos h.hk h.hC q
  have h₃ := zero_lt_one.trans_le h.hC
  have h₄ := h.hk
  unfold gapBudget meanCost
  positivity

variable [IsProbabilityMeasure μ]

theorem full (F : D.ConditionalDensity μ B) (hn : 0 < n) (ht : 0 ≤ t)
    (v : Vec J) (hv : ‖v‖ = 1) :
    (iid μ n).real {x | ∃ f ∈ A.extended, fullBudget K q C n J t <
      |⟪v,∑ i, sampleResidual F Q x f i⟫|} ≤ exp (-t) := by
  obtain ⟨hm,hb,hi,hc⟩ := h.weight hv
  have hw := selected_instruments D h.hm h.hg h.hv
  have hs := scalar_tail (expanded D) μ h.hne (expanded_pointwise A h.hpm)
    h.bo hm hb hi h.hC h.hJ h.hk hn ht hc
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hs
  rintro x ⟨f,hf,hx⟩
  refine ⟨f,hf,?_⟩
  unfold deviation
  rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),lt_div_iff₀ (by positivity)]
  change _ < |∑ i, direction (expanded D) μ (instrumentWeight D Q v) f (x i)|
  simp_rw [direction_eq F hw v (extended_meas A _ hf)]
  rw [inner_sum] at hx
  exact hx

theorem gap_variance (F : D.ConditionalDensity μ B) (hB : 0 ≤ B) (L : ℕ)
    (v : Vec J) (hv : ‖v‖ = 1) (f : D.eval '' S) :
    (∫ z, (direction (expanded D) μ (instrumentWeight D Q v) f.val z -
      direction (expanded D) μ (instrumentWeight D Q v) (A.lower L f) z)^2 ∂μ) <
      (2*(B+1))*eta L := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  have hw := selected_instruments D h.hm h.hg h.hv
  have hf := image_meas D S _ f.property
  have hg : Measurable (A.lower L f) := (A.band L f).lo_meas
  have he := hw.increment_feature measurable_fst F.kernel_bounded hB hf hg
    (A.member L f).1 (eta_pos L).le
    (fun x => (sub_le_sub ((A.member L f).2 x) le_rfl).trans (A.width L f x))
    h.hG (fun s => h.hg s.2) ⟨D.level.1.le,D.level.2.le⟩
  have hh := he.variance v
  rw [hv,one_pow,mul_one,sq_sqrt (mul_nonneg hB (eta_pos _).le),← F.joint_law,
    integral_map D.observation_meas.aemeasurable] at hh
  · simp only [Pi.sub_apply,inner_sub_right] at hh
    simp_rw [direction_eq F hw v hf,direction_eq F hw v hg]
    exact hh.trans_lt (by linarith [eta_pos L,mul_nonneg hB (eta_pos L).le])
  · rw [F.joint_law]
    exact (he.projection_lp v).integrable_sq.aestronglyMeasurable

theorem gap (F : D.ConditionalDensity μ B) (hB : 0 ≤ B) (hn : 0 < n)
    (ht : 0 ≤ t) (L : ℕ) (v : Vec J) (hv : ‖v‖ = 1) :
    (iid μ n).real {x | ∃ f : D.eval '' S, gapBudget K q C n J ((2*(B+1))*eta L) t <
      |⟪v,∑ i, (sampleResidual F Q x f.val i - sampleResidual F Q x (A.lower L f) i)⟫|} ≤
        exp (-t) := by
  obtain ⟨hm,hb,hi,hc⟩ := h.weight hv
  have hw := selected_instruments D h.hm h.hg h.hv
  have hs := local_scalar (expanded D) h.hne (expanded_pointwise A h.hpm)
    h.bo hm hb hi h.hC h.hJ h.hk hn ht
    (mul_pos (show 0 < 2*(B+1) by linarith) (eta_pos L)) hc
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hs
  rintro x ⟨f,hx⟩
  refine ⟨_,Or.inl f.property,_,A.lower_mem L f,h.gap_variance F hB L v hv f,
    ?_⟩
  simp_rw [direction_eq F hw v (image_meas D S _ f.property),
    direction_eq F hw v (extended_meas A _ (A.lower_mem L f))]
  simp only [inner_sum,inner_sub_right] at hx
  exact hx

end Data
end
end AHT.Power
