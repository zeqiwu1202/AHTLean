import AHT.Common.Spline.Constant
import AHT.Common.Kernel.Balanced

/-! A bounded, centered spline perturbation of the product measure.
The same δ works for all leading square blocks through N+1. -/
noncomputable section
open MeasureTheory Filter Set AHT.LowerBound.Bump AHT.Common.Support AHT.Common.Spline
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {κ d k w n : ℕ} [NeZero κ] [NeZero k] (X : BRS.Order κ d)
    (W : BRS.Order k w) (N : ℕ) (δ : ℝ)

def correction (z : Point w × Point d) :=
  ∑ i ∈ Finset.range N, column W (i+1) z.1 * column X (i+1) z.2

def density (z : Point w × Point d) := 1 + δ * correction X W N z

omit [NeZero κ] in
theorem col_square (i : ℕ) : MemLp (column X i) 2 (uniformCube d) :=
  square _ isCompact_Icc

omit [NeZero k] in
theorem density_row (y : Point w) :
    ∫ x, density X W N δ (y,x) ∂uniformCube d = 1 := by
  have hi (i) : Integrable (fun x => column W (i+1) y * column X (i+1) x) (uniformCube d) :=
    ((col_square X (i+1)).integrable (by norm_num)).const_mul _
  have he : Integrable (fun x => correction X W N (y,x)) (uniformCube d) :=
    integrable_finsetSum _ (fun i _ => hi i)
  unfold density
  rw [integral_add (integrable_const _) (he.const_mul _),integral_const_mul]
  unfold correction
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [integral_const_mul,column_mean X (Nat.succ_ne_zero _)]

omit [NeZero κ] in
theorem density_col (x : Point d) :
    ∫ y, density X W N δ (y,x) ∂uniformCube w = 1 := by
  have he (y) : density X W N δ (y,x) = density W X N δ (x,y) := by
    unfold density correction
    simp only [mul_comm (column W _ _)]
  simp_rw [he]
  exact density_row _ _ _ _ _

theorem cube_ae (d : ℕ) : ∀ᵐ x ∂uniformCube d, x ∈ cube d :=
  ae_restrict_mem measurableSet_Icc

theorem exists_density :
    ∃ δ : ℝ, 0 < δ ∧ Balanced (uniformCube w) (uniformCube d) (density X W N δ) := by
  have hc : Continuous (correction X W N) := by unfold correction; fun_prop
  obtain ⟨C,hC⟩ := ((show IsCompact (cube w) from isCompact_Icc).prod
    (show IsCompact (cube d) from isCompact_Icc)).exists_bound_of_continuousOn hc.continuousOn
  let δ := (|C|+1)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,⟨(continuous_const.add (continuous_const.mul hc)).measurable,?_,
    Eventually.of_forall (density_row X W N δ),Eventually.of_forall (density_col X W N δ)⟩⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cube_ae w),
    Measure.quasiMeasurePreserving_snd.ae (cube_ae d)] with z hz hx
  have hb := hC z ⟨hz,hx⟩
  rw [Real.norm_eq_abs] at hb
  have he : δ*(|C|+1) = 1 := inv_mul_cancel₀ (by positivity)
  unfold density
  have hl : -(|C|+1) ≤ correction X W N z := by linarith [(abs_le.mp hb).1,le_abs_self C]
  linarith [mul_le_mul_of_nonneg_left hl hd.le]

end AHT.Common.Kernel
