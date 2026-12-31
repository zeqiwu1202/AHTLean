import AHT.UpperBound.Threshold

/-! The three assertions of Lemma B.6 together, with the structural norm
taken under the marginal law of X. The extended norm version also covers
measurable structural functions whose difference need not be square integrable. -/

noncomputable section
open MeasureTheory Filter
namespace AHT.Design.ConditionalDensity
variable {ι H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ] {B : ℝ}

theorem marginal_lipschitz (F : D.ConditionalDensity μ B) (hB : 0 ≤ B) (f g : H)
    (hx : MemLp (D.eval f - D.eval g) 2 (μ.map D.x)) :
    ‖D.moment μ f - D.moment μ g‖ ≤ B * ‖hx.toLp _‖ := by
  have hm : MeasurePreserving D.x μ (μ.map D.x) := ⟨D.x_meas,rfl⟩
  exact (F.moment_lipschitz f g hB (hx.comp_measurePreserving hm)).trans_eq
    (congrArg (B * ·) (Lp.norm_compMeasurePreserving (hx.toLp _) hm))

theorem marginal_lipschitz_all (F : D.ConditionalDensity μ B) (hB : 0 < B) (f g : H) :
    ENNReal.ofReal ‖D.moment μ f - D.moment μ g‖ ≤
      ENNReal.ofReal B * eLpNorm (D.eval f - D.eval g) 2 (μ.map D.x) := by
  by_cases ht : eLpNorm (D.eval f - D.eval g) 2 (μ.map D.x) = ⊤
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hB)]
    exact le_top
  have hx : MemLp (D.eval f - D.eval g) 2 (μ.map D.x) :=
    ⟨((D.eval_meas f).sub (D.eval_meas g)).aestronglyMeasurable,lt_top_iff_ne_top.mpr ht⟩
  have he := ENNReal.ofReal_le_ofReal (F.marginal_lipschitz hB.le f g hx)
  rwa [Lp.norm_toLp, ENNReal.ofReal_mul hB.le, ENNReal.ofReal_toReal ht] at he

variable [Fintype ι] [DecidableEq ι] {q : ι → Z → ℝ}

theorem weighted_threshold_overlap_all (F : D.ConditionalDensity μ B) (hB : 0 < B)
    {l u : X → ℝ} (hl : Measurable l) (hu : Measurable u)
    {η : ℝ} (hη : 0 ≤ η) (hwidth : ∀ x, u x - l x ≤ η)
    (hm : ∀ i, Measurable[D.info] (q i)) (hq : ∀ i, MemLp (q i) 2 μ)
    (gram : ∀ i j, ∫ z, q i z * q j z ∂μ = if i = j then 1 else 0) :
    (∀ v : EuclideanSpace ℝ ι,
      (∫ z in D.strip l u, (linearForm q v z)^2 ∂μ) ≤ B * η * ‖v‖^2 ∧
      (∫ z in D.strip l u, |linearForm q v z| ∂μ) ≤ B * η * ‖v‖) ∧
    ∀ f g : H, ENNReal.ofReal ‖D.moment μ f - D.moment μ g‖ ≤
      ENNReal.ofReal B * eLpNorm (D.eval f - D.eval g) 2 (μ.map D.x) :=
  ⟨F.weighted_threshold_overlap hB.le hl hu hη hwidth hm hq gram,
    F.marginal_lipschitz_all hB⟩

end AHT.Design.ConditionalDensity
