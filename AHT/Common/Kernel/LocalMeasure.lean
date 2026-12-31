import AHT.Common.Kernel.Balanced
import AHT.Common.Kernel.Cover

/-! A rank-one correction to a block average, with the unnormalized
restricted marginal. -/
noncomputable section
open MeasureTheory Filter Set
namespace AHT.Common.Kernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def localDensity (μ : Measure X) (k : X → ℝ) (a : ℝ) (z : X × X) :=
  (μ.real univ)⁻¹ - a * k z.1 * k z.2

variable {k : X → ℝ} {a : ℝ}

theorem local_row (hi : Integrable k μ) (hm : ∫ x, k x ∂μ = 0) (a : ℝ) :
    ∀ᵐ x ∂μ, ∫ y, localDensity μ k a (x,y) ∂μ = 1 := by
  by_cases hn : μ = 0
  · simp [hn]
  have hp : μ.real univ ≠ 0 := fun h => hn (Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h))
  filter_upwards with x
  simp only [localDensity]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,hm,
    integral_const,smul_eq_mul,mul_inv_cancel₀ hp,mul_zero,sub_zero]

theorem local_balanced (hk : Measurable k) (hi : Integrable k μ)
    (hm : ∫ x, k x ∂μ = 0) (ha : 0 ≤ a)
    (hb : ∀ᵐ x ∂μ, a * k x ^ 2 * μ.real univ ≤ 1) :
    Balanced μ μ (localDensity μ k a) := by
  refine ⟨by unfold localDensity; fun_prop,?_,local_row hi hm a,?_⟩
  · by_cases hn : μ = 0
    · simp [hn]
    have hp : 0 < μ.real univ := lt_of_le_of_ne measureReal_nonneg fun h =>
      hn (Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae hb] with z h₁ h₂
    unfold localDensity
    rw [sub_nonneg,← one_div, le_div_iff₀ hp]
    nlinarith [mul_nonneg (mul_nonneg ha hp.le) (sq_nonneg (k z.1 - k z.2))]
  · filter_upwards [local_row hi hm a] with y hy
    refine Eq.trans (integral_congr_ae ?_) hy
    filter_upwards with x
    unfold localDensity
    ring

theorem local_integral (h : Balanced μ μ (localDensity μ k a)) (hk : MemLp k 2 μ)
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ z, f z.2 * g z.1 ∂tilt μ μ (localDensity μ k a) =
      ∫ y, ((μ.real univ)⁻¹ * (∫ x, f x ∂μ) - (a * ∫ x, k x * f x ∂μ) * k y) * g y ∂μ := by
  have hi := hf.integrable (by norm_num)
  have hj := hg.integrable (by norm_num)
  have h₁ : Integrable (fun x => k x * f x) μ := hk.integrable_mul hf
  have h₂ : Integrable (fun x => k x * g x) μ := hk.integrable_mul hg
  rw [h.integral]
  have he (z : X × X) : localDensity μ k a z * (f z.2 * g z.1) =
      (μ.real univ)⁻¹ * (g z.1 * f z.2) - a * ((k z.1*g z.1) * (k z.2*f z.2)) := by
    unfold localDensity
    ring
  simp_rw [he]
  rw [integral_sub ((hj.mul_prod hi).const_mul _) ((h₂.mul_prod h₁).const_mul _),
    integral_const_mul,integral_const_mul,integral_prod_mul,
    integral_prod_mul (fun x => k x*g x) (fun x => k x*f x)]
  simp_rw [sub_mul, mul_assoc (a * ∫ x, k x * f x ∂μ)]
  rw [integral_sub (hj.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul]
  ring

end AHT.Common.Kernel
