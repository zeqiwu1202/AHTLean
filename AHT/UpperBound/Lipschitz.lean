import AHT.Core.Density

/-! Lemma B.6, L² continuity of the moment map. Conditioning first on
(X,W) avoids any pointwise regularity requirement for a version given W. -/
open MeasureTheory Filter Set
noncomputable section
namespace AHT.Design.ConditionalDensity
variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
    {B : ℝ} (F : D.ConditionalDensity μ B)

include F

private theorem one_sided (f g : H) :
    ∀ᵐ z ∂μ, μ[D.score f - D.score g | D.xwInfo] z ≤
      B * max (D.eval f (D.x z) - D.eval g (D.x z)) 0 := by
  let s := D.strip (D.eval g) (D.eval f)
  let i := s.indicator (fun _ => (1 : ℝ))
  have hi : Integrable i μ := (integrable_const _).indicator
    (D.strip_meas (D.eval_meas g) (D.eval_meas f))
  have h : D.score f - D.score g ≤ᵐ[μ] i := by
    filter_upwards with z
    by_cases hf : D.Y z ≤ D.eval f (D.x z) <;>
      by_cases hg : D.Y z ≤ D.eval g (D.x z) <;>
      simp [score, below, i, s, strip, hf, hg, ← not_le]
  have h₁ := ((D.score_mem μ f).sub (D.score_mem μ g)).integrable (by norm_num)
  filter_upwards [condExp_mono (m := D.xwInfo) h₁ hi h,
    F.strip_prob (D.eval_meas g) (D.eval_meas f)] with z hz hprob
  exact hz.trans hprob.2

theorem score_difference (f g : H) (hb : 0 ≤ B) :
    ∀ᵐ z ∂μ, |μ[D.score f - D.score g | D.xwInfo] z| ≤
      B * |D.eval f (D.x z) - D.eval g (D.x z)| := by
  have he := condExp_neg (μ := μ) (D.score f - D.score g) D.xwInfo
  rw [neg_sub] at he
  filter_upwards [F.one_sided f g, F.one_sided g f, he] with z hz hrev hneg
  rw [hneg, Pi.neg_apply, ← neg_sub (D.eval f (D.x z))] at hrev
  apply abs_le'.mpr
  exact ⟨hz.trans (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hb),
    hrev.trans (mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) hb)⟩

theorem moment_lipschitz (f g : H) (hb : 0 ≤ B)
    (hX : MemLp (fun z => D.eval f (D.x z) - D.eval g (D.x z)) 2 μ) :
    ‖D.moment μ f - D.moment μ g‖ ≤ B * ‖hX.toLp _‖ := by
  have hs := (D.score_mem μ f).sub (D.score_mem μ g)
  have hc := hs.condExp (m := D.xwInfo)
  have he : D.moment μ f - D.moment μ g =
      (condExpL2 ℝ ℝ D.info_le (hc.toLp _) : Lp ℝ 2 μ) := by
    apply Lp.ext
    have ht := condExp_condExp_of_le (μ := μ) (f := D.score f - D.score g)
      (show D.info ≤ D.xwInfo from le_sup_right) D.xwInfo_le
    have hf := (D.score_mem μ f).integrable (by norm_num)
    have hg := (D.score_mem μ g).integrable (by norm_num)
    refine (Lp.coeFn_sub _ _).trans ?_
    refine (EventuallyEq.sub (D.moment_ae μ f) (D.moment_ae μ g)).trans ?_
    exact (condExp_sub hf hg D.info).symm.trans
      (ht.symm.trans (hc.condExpL2_ae_eq_condExp (𝕜 := ℝ) D.info_le).symm)
  rw [he]
  apply (norm_condExpL2_coe_le (𝕜 := ℝ) D.info_le (hc.toLp _)).trans
  have hB : B * ‖hX.toLp _‖ = ‖B • hX.toLp _‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  rw [hB]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hc.coeFn_toLp, Lp.coeFn_smul B (hX.toLp _), hX.coeFn_toLp,
    F.score_difference f g hb] with z hz hw hy hu
  rw [hz, hw, Pi.smul_apply, hy, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
    abs_mul, abs_of_nonneg hb]
  exact hu

end AHT.Design.ConditionalDensity
