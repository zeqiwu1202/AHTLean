import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import AHT.Size.DesignMoments

/-! Fixed-dimensional null limit. The limiting vector has independent
standard normal entries. Squaring its norm defines the chi-square law. -/
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Motivation
open Size
variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ] {h : H}
    {j : ℕ} {b : W → EuclideanSpace ℝ (Fin j)} {G J : ℝ}

abbrev sample (μ : Measure Z) (n : ℕ) := Measure.pi fun _ : Fin n => μ
abbrev E (j : ℕ) := EuclideanSpace ℝ (Fin j)
def normalSum (X : Z → E j) (n : ℕ) (z : Fin n → Z) :=
  (√(n:ℝ))⁻¹ • ∑ i, X (z i)

theorem direction (X : Z → E j) (hm : Measurable X) {u : E j}
    (n : ℕ) (a : ℝ) :
    charFun ((sample μ n).map (normalSum X n)) (a • u) =
    (charFun (μ.map (fun z => ⟪u,X z⟫)) ((√(n:ℝ))⁻¹ * a)) ^ n := by
  let f (z : Z) := ⟪u,X z⟫
  have hf : Measurable f := by unfold f; fun_prop
  let Y (i : Fin n) (z : Fin n → Z) := f (z i)
  have hY (i : Fin n) : Measurable (Y i) := hf.comp (measurable_pi_apply i)
  have hi : iIndepFun Y (sample μ n) :=
    iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hf.aemeasurable)
  have he (i : Fin n) : (sample μ n).map (Y i) = μ.map f := by
    change (sample μ n).map (f ∘ Function.eval i) = _
    rw [← Measure.map_map hf (measurable_pi_apply i),sample,Measure.pi_map_eval]
    simp
  have hm' : Measurable (∑ i, Y i) := by
    simpa only [← Finset.sum_apply] using (Finset.measurable_sum Finset.univ fun i _ => hY i)
  calc
    _ = charFun ((sample μ n).map (fun z => (√(n:ℝ))⁻¹ * (∑ i, Y i) z)) a := by
      have hn : Measurable (normalSum X n) := by unfold normalSum; fun_prop
      rw [charFun_apply, charFun_apply_real,
        integral_map hn.aemeasurable (by fun_prop),
        integral_map (measurable_const.mul hm').aemeasurable (by fun_prop)]
      apply integral_congr_ae
      refine .of_forall fun z => ?_
      simp only [normalSum, real_inner_smul_right,real_inner_smul_left,
        real_inner_comm _ u,sum_inner,Finset.sum_apply,Y,f]
      push_cast
      ring_nf
    _ = _ := by
      rw [charFun_map_mul_comp hm'.aemeasurable, hi.charFun_map_sum_eq_prod
        (fun i => (hY i).aemeasurable)]
      simp [he,f]

theorem vector_limit (p : Projected D μ b G J) (hz : D.moment μ h = 0) :
    TendstoInDistribution (normalSum (standardized D b h)) atTop id
      (sample μ) (stdGaussian (E j)) where
  forall_aemeasurable n := by
    have hm := p.measurable h
    apply Measurable.aemeasurable
    unfold normalSum
    fun_prop
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    change Tendsto (fun n => charFun ((sample μ n).map (normalSum _ n)) t) _
      (𝓝 (charFun ((stdGaussian (E j)).map id) t))
    rw [Measure.map_id,charFun_stdGaussian]
    by_cases ht : t = 0
    · subst t
      have hm (n : ℕ) : Measurable (normalSum (standardized D b h) n) := by
        have := p.measurable h
        unfold normalSum
        fun_prop
      simp [charFun_zero,measureReal_def,Measure.map_apply (hm _) MeasurableSet.univ]
    let u := ‖t‖⁻¹ • t
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,ht]
    have htu : ‖t‖ • u = t := smul_inv_smul₀ (norm_ne_zero_iff.mpr ht) t
    let f (z : Z) := ⟪u,standardized D b h z⟫
    have hf : Measurable f := by have := p.measurable h; unfold f; fun_prop
    have hi : Integrable (standardized D b h) μ :=
      (integrable_const _).mono' (p.measurable h).aestronglyMeasurable (.of_forall (p.bound h))
    have hc : μ[f] = 0 := by
      unfold f
      rw [integral_inner hi,p.centered hz,inner_zero_right]
    have hs : μ[f ^ 2] = 1 := by
      simpa [f,Pi.pow_def,sq,hu,real_inner_self_eq_norm_sq] using p.isotropic_standardized hz u u
    refine (tendsto_charFun_inv_sqrt_mul_pow hf.aemeasurable hc hs ‖t‖).congr'
      (.of_forall fun n => ?_)
    simpa only [htu] using (direction (μ := μ) (u := u) _ (p.measurable h) n ‖t‖).symm

end AHT.Motivation
