import AHT.LowerBound.Slope

/-! Conditional cancellation and a uniform second moment bound for the
coordinate score under the single-observation law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AHT.LowerBound
open Response Design Bump

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : Model d J μ}

namespace Model
variable (P : Model d J μ)

def tailConst : ℝ := 2 / (1-P.τ) + 2 / P.τ

theorem tailConst_pos : 0 < P.tailConst := by
  have hτ := P.τ₀
  have hτ' := sub_pos.mpr P.τ₁
  unfold tailConst
  positivity

theorem scale_bound : P.c ^ 2 * P.tailConst ≤ P.V^2 / 32 := by
  have hτ := P.τ₀
  have hτ' := sub_pos.mpr P.τ₁
  have hv := P.V₀
  have hc : 1 ≤ P.C := by unfold C; linarith [P.K₀, P.K₁, P.B₀, P.T₀]
  have ha := lt_min hτ hτ'
  have hb := lt_min zero_lt_one hv
  have hm : min P.τ (1-P.τ)^2 ≤ P.τ*(1-P.τ) := by
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) ha.le hτ.le
  have he : P.c ≤ min P.τ (1-P.τ)*P.V/8 := by
    unfold c scale
    apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
  have hh : P.tailConst = 2/(P.τ*(1-P.τ)) := by
    unfold tailConst
    field_simp
    ring
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ P.c_pos.le he 2) P.tailConst_pos.le)
  rw [hh, div_pow, mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg P.V)) (by positivity))
    (by positivity : 0 ≤ 2/(P.τ*(1-P.τ))))
  field_simp
  norm_num

variable [IsProbabilityMeasure μ] (g : P.Functions)

theorem U_abs (x : X) (w : Point d) (D : Point d → ℝ) (y : ℝ) :
    |P.U g.val x w D y| ≤ P.c * P.tailConst * |D w| := by
  have hb {U : Set ℝ} {a b : ℝ} (ha : 0 < a) (hab : 1/a ≤ b) :
      |P.c * D w / a * U.indicator 1 y| ≤ P.c * |D w| * b := by
    have hc := P.c_pos
    have hi : |U.indicator (1 : ℝ → ℝ) y| ≤ 1 := by
      by_cases h : y ∈ U <;> simp [h]
    rw [abs_mul, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hc]
    apply le_trans (mul_le_of_le_one_right (by positivity) hi)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  have hr : 1 / P.hi g.val x w ≤ 2 / (1 - P.τ) := by
    rw [div_le_div_iff₀ (P.hi_pos x w g.property) (sub_pos.mpr P.τ₁)]
    linarith [P.hi_lower x w g.property]
  have hl : 1 / P.lo g.val x w ≤ 2 / P.τ := by
    rw [div_le_div_iff₀ (P.lo_pos x w g.property) P.τ₀]
    linarith [P.lo_lower x w g.property]
  unfold U
  refine (abs_sub _ _).trans ((add_le_add (hb (P.hi_pos x w g.property) hr)
    (hb (P.lo_pos x w g.property) hl)).trans_eq ?_)
  unfold tailConst
  ring

end Model

namespace BoundaryFamily
variable (F : BoundaryFamily P) (g : P.Functions) (j : Fin J)

def scoreU (z : Model.Obs d X) := P.U g.val z.2.1 z.1 (F.slope j) z.2.2

theorem slope_continuous : Continuous (F.slope j) := by
  have hs : Continuous (fun w => ∑ i, P.G.b i w) :=
    continuous_finsetSum _ (fun i _ => P.G.b_continuous i)
  exact (continuous_const.mul ((P.G.b_continuous j).sub (hs.div_const _))).add
    (continuous_const.mul (P.G.u_continuous _))

variable [IsProbabilityMeasure μ]

theorem score_measurable : Measurable (F.scoreU g j) := by
  have hw : Measurable (Prod.fst : Model.Obs d X → Point d) := measurable_fst
  have hx : Measurable (fun z : Model.Obs d X => z.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun z : Model.Obs d X => z.2.2) := measurable_snd.comp measurable_snd
  have hm (y : ℝ) : Measurable (fun z : Model.Obs d X =>
      cdf (P.H z.2.1 z.1) P.τ P.c (P.avg g.val z.1) y) :=
    measurable_const.add (measurable_const.mul (((P.H_measurable y).comp
      (hw.prodMk hx)).sub ((P.avg_measurable g.property).comp hw)))
  have hk : Measurable (fun z : Model.Obs d X => P.c * F.slope j z.1) :=
    measurable_const.mul ((F.slope_continuous j).measurable.comp hw)
  have hind {S : Set ℝ} (hS : MeasurableSet S) : Measurable
      (fun z : Model.Obs d X => S.indicator (1 : ℝ → ℝ) z.2.2) :=
    (measurable_const.indicator hS).comp hy
  exact ((hk.div (measurable_const.sub (hm P.B))).mul
      (hind (S := right P.B) measurableSet_Icc)).sub
    ((hk.div (hm (-P.B))).mul (hind (S := left P.B) measurableSet_Icc))

theorem score_mem : MemLp (F.scoreU g j) 2 (P.obsLaw g) := by
  have hs := MemLp.ae_eq (F.slope_rep j) (Lp.memLp (F.slopeVector j))
  have hi := (hs.comp_measurePreserving (P.projection g)).abs.const_mul (P.c * P.tailConst)
  apply hi.mono' (F.score_measurable g j).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs]
  exact P.U_abs g z.2.1 z.1 (F.slope j) z.2.2

theorem score_mean : ∫ z, F.scoreU g j z ∂P.obsLaw g = 0 := by
  haveI := P.conditional_markov g.property
  haveI := P.yKernel_markov g.property
  have hi := (F.score_mem g j).integrable (by norm_num)
  unfold Model.obsLaw Model.joint at hi ⊢
  have ha := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1
  rw [Measure.integral_compProd hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ha] with w hw
  unfold Model.conditional at hw ⊢
  rw [ProbabilityTheory.integral_compProd hw]
  simp only [scoreU, P.U_mean _ _ g.property, integral_zero, Pi.zero_apply]

theorem score_sq_bound :
    ∫ z, (F.scoreU g j z)^2 ∂P.obsLaw g ≤
    P.c^2 * P.tailConst * ∫ w, F.slope j w ^ 2 ∂P.G.law := by
  haveI := P.conditional_markov g.property
  haveI := P.yKernel_markov g.property
  have hi := (F.score_mem g j).integrable_sq
  unfold Model.obsLaw Model.joint at hi ⊢
  obtain ⟨ha,hb⟩ := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  have hsquare (x : ℝ) : ‖x^2‖ = x^2 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [hsquare] at hb
  have hs := (MemLp.ae_eq (F.slope_rep j) (Lp.memLp (F.slopeVector j))).integrable_sq
  rw [Measure.integral_compProd hi, ← integral_const_mul]
  apply integral_mono_ae hb (hs.const_mul _)
  filter_upwards [ha] with w hw
  unfold Model.conditional at hw ⊢
  rw [ProbabilityTheory.integral_compProd hw]
  have he := hw.integral_compProd
  have hu (x : X) :
      (∫ y, F.scoreU g j (w,x,y) ^ 2 ∂P.yKernel g.val (w,x)) ≤
      P.c^2 * P.tailConst * F.slope j w ^ 2 := by
    apply le_trans (P.U_sq_bound x w g.property (F.slope j))
    unfold Model.tailConst
    exact le_of_eq (by ring)
  have h := integral_mono he (integrable_const (P.c^2 * P.tailConst * F.slope j w ^ 2)) hu
  simpa using h


/-- Uniform second moment bound for a single coordinate. -/
theorem coordinate_second_moment :
    ∫ z, (F.scoreU g j z)^2 ∂P.obsLaw g ≤ P.ν^2 * F.δ^2 / (32 * J) := by
  have hv := P.V₀
  have hj : 0 < (J:ℝ) := by exact_mod_cast P.G.count
  have hc₀ : c₀ P.G.bound ≤ 1/8 := by
    unfold c₀
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith [le_max_left (1 : ℝ) P.G.bound]
  have hc : (1/2 + c₀ P.G.bound)^2 ≤ 1 :=
    pow_le_one₀ (by linarith [c₀_pos P.G.bound]) (by linarith)
  have hsl := F.slope_second j
  have hs : (∫ w, F.slope j w ^ 2 ∂P.G.law) ≤
      P.ν^2 * F.δ^2 / (J * P.V^2) := by
    apply hsl.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hc
  apply (F.score_sq_bound g j).trans
  apply le_trans (mul_le_mul P.scale_bound hs
    (integral_nonneg fun _ => sq_nonneg _) (by positivity))
  field_simp
  exact le_rfl

end BoundaryFamily
end AHT.LowerBound
