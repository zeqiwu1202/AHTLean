import AHT.Power.Linear
import AHT.UpperBound.Bridge
import AHT.UpperBound.Frames

/-!
# Selected dimension and whitened coordinates for B.15

The matrix Aᵀ is a linear isometry. Its adjoint maps the whitened
instrument b to the coordinates used in the test. The synthesis map U
represents these same coordinates inside the conditional moment space.
-/

namespace AHT.Power

noncomputable section
open Real MeasureTheory Blocks Spectral Submodule
open scoped RealInnerProductSpace

variable {n s w J : ℝ}

theorem rate_le_one (hn : 1 ≤ n) (hw : 0 < w) (hs : w < s) : rate n s w ≤ 1 := by
  have hn' := zero_lt_one.trans_le hn
  have hs' := hw.trans hs
  have h₁ : √(log (log n)) / n ≤ 1 := by
    rw [div_le_iff₀ hn',one_mul,sqrt_le_left hn'.le]
    exact ((log_le_self (log_nonneg hn)).trans (log_le_self hn'.le)).trans (by nlinarith)
  unfold rate
  rw [max_eq_left hs.le]
  exact max_le (max_le (rpow_le_one (by positivity) h₁ (by positivity))
    (rpow_le_one_of_one_le_of_nonpos hn (by
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))))
    (rpow_le_one_of_one_le_of_nonpos hn (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by positivity)))

theorem selected_scale (hn : 1 ≤ n) (hw : 3/4 < w) (hs : w < s)
    (hj : 1 ≤ J) (hgrid : J ≤ 2 * rate n s w ^ (-(1/w))) :
    Linear.Scale (1/s) 2 n J (rate n s w) := by
  have hn' := zero_lt_one.trans_le hn
  have hw' : 0 < w := by linarith
  have hs' := hw'.trans hs
  have hd : 0 < rate n s w :=
    (rpow_pos_of_pos hn' _).trans_le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd' := rate_le_one hn hw' hs
  refine ⟨by positivity,(div_le_iff₀ hs').mpr (by linarith),by norm_num,hn,hj,hd,hd',?_,?_⟩
  · exact (inv_le_iff_one_le_mul₀ hn').mpr (by rw [mul_comm]; exact lemma_B16_rate hn' hw' hs)
  · refine hgrid.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hd hd' ?_) (by norm_num))
    exact neg_le_neg ((div_le_iff₀ hw').mpr (by linarith))

variable {I X W Z E : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {j k : ℕ} (D : Design I X W Z) {μ : Measure Z} {B Λ C : ℝ}

def rowInstrument (A : Vec j →ₗᵢ[ℝ] Vec k) (b : W → Vec k) (w : W) :=
  analysisMap A (b w)

theorem row_meas (A : Vec j →ₗᵢ[ℝ] Vec k) {b : W → Vec k} (hb : StronglyMeasurable b) :
    StronglyMeasurable (rowInstrument A b) :=
  (analysisMap A).continuous.comp_stronglyMeasurable hb

omit [MeasurableSpace W] in
theorem row_bound (A : Vec j →ₗᵢ[ℝ] Vec k) {b : W → Vec k}
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hk : k ≤ Λ*j) (hb : ∀ y, ‖b y‖ ≤ C*√k) (y : W) :
    ‖rowInstrument A b y‖ ≤ C * √Λ * √j := by
  have hh : ‖analysisMap A (b y)‖ ≤ ‖b y‖ :=
    le_of_sq_le_sq (by linarith [split_norm A (b y),sq_nonneg ‖residual A (b y)‖]) (norm_nonneg _)
  rw [mul_assoc,← sqrt_mul hΛ]
  exact hh.trans ((hb y).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hk) hC))

theorem row_isometry (A : Vec j →ₗᵢ[ℝ] Vec k) {b : W → Vec k}
    (hb : ∀ v, (∫ z, ⟪v,b (D.w z)⟫^2 ∂μ) = ‖v‖^2) (v : Vec j) :
    (∫ z, ⟪v,rowInstrument A b (D.w z)⟫^2 ∂μ) = ‖v‖^2 := by
  simp_rw [rowInstrument,analysisMap,ContinuousLinearMap.adjoint_inner_right]
  exact (hb (A v)).trans (by rw [A.norm_map])

theorem coordinate_norm (U : Vec j →ₗᵢ[ℝ] E)
    {y : Vec j} {g : E} (hy : ∀ v, ⟪v,y⟫ = ⟪U v,g⟫) :
    ‖(LinearMap.range U.toLinearMap).starProjection g‖ = ‖y‖ := by
  have h : U y = (LinearMap.range U.toLinearMap).starProjection g := by
    symm
    refine eq_starProjection_of_mem_orthogonal (K := LinearMap.range U.toLinearMap) ⟨y,rfl⟩ ((mem_orthogonal _ _).mpr ?_)
    rintro _ ⟨v,rfl⟩
    change ⟪U v,g-U y⟫ = 0
    rw [inner_sub_right,U.inner_map_map,hy,sub_self]
  rw [← h,U.norm_map]

end
end AHT.Power
