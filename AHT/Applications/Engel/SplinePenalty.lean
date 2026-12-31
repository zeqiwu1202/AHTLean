import AHT.Applications.Engel.AffineResidual
import AHT.Applications.Engel.AnnualPenalty

/-! Diagonal form of the annual penalty in the univariate spline space. -/
noncomputable section
open MeasureTheory AHT.Regularization ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal
namespace AHT.Applications.Engel.Quantile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W Z : Type} [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}

def centered (V : E →ₗ[ℝ] (Affine.Domain → ℝ)) (u : Fin n → Affine.Domain) :
    E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp _ fun i => V x (u i) - Regularization.average (V x ∘ u)
  map_add' x y := by
    ext i
    simp [Regularization.average,Finset.sum_add_distrib,add_div]
    ring
  map_smul' c x := by
    ext i
    simp [Regularization.average,← Finset.mul_sum]
    ring

theorem centered_norm (V : E →ₗ[ℝ] (Affine.Domain → ℝ)) (u : Fin n → Affine.Domain) (x : E) :
    ‖centered V u x‖^2 / (n : ℝ) = dispersion (V x ∘ u) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dispersion,centered,Real.norm_eq_abs,sq_abs]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem penalty_on_support (D : Design E Affine.Domain W Z)
    (z : Fin n → Z) (X : Set Affine.Domain) (hp : 0 < mixedVolume ∅ X)
    (hfin : mixedVolume ∅ X < ∞) (hXm : MeasurableSet X) (x : E)
    {K : ℝ} (hk : ∀ t ∈ X, |D.eval x t| ≤ K) :
    penalty (uniformReference ((mixedVolume ∅).restrict X)) (affineClass id) D z x =
      mixedPenalty ∅ X D z x := by
  let μ := (mixedVolume ∅).restrict X
  let f := X.indicator (D.eval x)
  have hf : Measurable f := (D.eval_meas x).indicator hXm
  have hb (t) : |f t| ≤ max K 0 := by
    by_cases h : t ∈ X
    · exact (show f t = _ from Set.indicator_of_mem h _).symm ▸ (hk t h).trans (le_max_left ..)
    · simp [f,h]
  have he : f =ᵐ[μ] D.eval x :=
    ae_restrict_of_forall_mem hXm fun _ ht => Set.indicator_of_mem ht _
  have hu : f =ᵐ[uniformReference μ] D.eval x := Measure.ae_smul_measure he _
  have hc : costs (uniformReference μ) (affineClass id) (D.eval x) =
      costs (uniformReference μ) (affineClass id) f := by
    have ha (ℓ : Affine.Domain → ℝ) :
        (fun t => (D.eval x t - ℓ t)^2) =ᵐ[uniformReference μ] (fun t => (f t - ℓ t)^2) := by
      filter_upwards [hu] with t ht
      rw [ht]
    ext r
    simp only [costs,Set.mem_setOf_eq,integrable_congr (ha _),integral_congr_ae (ha _)]
  have ha : affineError μ f = affineError μ (D.eval x) := by
    unfold affineError
    refine iInf_congr fun ℓ => iInf_congr fun _ => lintegral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [ht]
  by_cases hz : dispersion (D.Y ∘ z) = 0
  · rw [mixedPenalty_zero _ _ _ _ _ hz,penalty,hz,div_zero]
  rw [mixedPenalty,if_neg hz,penalty,hc,normalized_affineError
    (by simpa [μ] using hp) (by simpa [μ] using hfin) hf hb,ha]
  simp [μ,Measure.real]

theorem spline_penalty [FiniteDimensional ℝ E] (D : Design E Affine.Domain W Z)
    (z : Fin n → Z) (X : Set Affine.Domain) (hp : 0 < mixedVolume ∅ X)
    (hfin : mixedVolume ∅ X < ∞) (hXm : MeasurableSet X) (hX : ∃ K, ∀ t ∈ X, |t 0| ≤ K)
    (V : E →ₗ[ℝ] (Affine.Domain → ℝ)) (hlin : ∀ x, D.eval x = V x)
    (hb : ∀ x, ∃ K, ∀ t ∈ X, |D.eval x t| ≤ K) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (w : Fin (Module.finrank ℝ E) → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ x, 9 * mixedPenalty ∅ X D z x = ∑ i, w i * ⟪b i, x⟫^2 := by
  let μ := (mixedVolume ∅).restrict X
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  letI : IsProbabilityMeasure (uniformReference μ) := by
    refine ⟨?_⟩
    rw [uniformReference,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa [μ] using hp.ne') (measure_ne_top μ _)
  have hm (x) : MemLp (V x) 2 (uniformReference μ) := by
    rw [← hlin]
    obtain ⟨K,hK⟩ := hb x
    refine MemLp.of_bound (D.eval_meas x).aestronglyMeasurable K ?_
    refine Measure.ae_smul_measure ?_ (μ Set.univ)⁻¹
    exact ae_restrict_of_forall_mem hXm fun t ht => by simpa using hK t ht
  have hl (c) : MemLp (Affine.line c) 2 (uniformReference μ) := by
    obtain ⟨K,hK⟩ := hX
    change MemLp (fun t : Affine.Domain => c 0 + c 1 * t 0) 2 _
    refine MemLp.of_bound ((measurable_const.add (measurable_const.mul (measurable_pi_apply 0))).aestronglyMeasurable) (|c 0| + |c 1| * K) ?_
    refine Measure.ae_smul_measure ?_ (μ Set.univ)⁻¹
    apply (ae_restrict_of_forall_mem hXm)
    intro t ht
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK t ht) (abs_nonneg _)
  obtain ⟨B,hB⟩ := Affine.best V hm hl
  let A := (centered V (D.x ∘ z)).toContinuousLinearMap
  let F := B.toContinuousLinearMap
  let T := (9 / dispersion (D.Y ∘ z)) •
    ((n:ℝ)⁻¹ • ((adjoint A).comp A) + (adjoint F).comp F)
  have hT : T.IsPositive :=
    (((isPositive_adjoint_comp_self A).smul_of_nonneg (by positivity)).add
      (isPositive_adjoint_comp_self F)).smul_of_nonneg
        (div_nonneg (by norm_num) (dispersion_nonneg _))
  obtain ⟨b,w,hw,he⟩ := penalty_coordinates T hT
  refine ⟨b,w,hw,fun x => ?_⟩
  rw [← he, ← penalty_on_support D z X hp hfin hXm x (hb x).choose_spec, penalty, hlin x]
  rw [hB, ← centered_norm]
  simp only [T,smul_apply,add_apply,comp_apply,real_inner_smul_right,inner_add_right,
    adjoint_inner_right,real_inner_self_eq_norm_sq]
  rw [show A x = centered V (D.x ∘ z) x from rfl, show F x = B x from rfl]
  ring

end AHT.Applications.Engel.Quantile
