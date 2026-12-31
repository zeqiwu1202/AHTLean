import AHT.Power.Feature

/-! Covariance traces for independent centered observations. -/

namespace AHT.Power.Feature

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {μ : Measure Z} [IsProbabilityMeasure μ]
  {X Y : Z → E} {R S σ τ : ℝ} {j : ℕ} (e : OrthonormalBasis (Fin j) ℝ E)

def covMatrix (μ : Measure Z) (X : Z → E) : Matrix (Fin j) (Fin j) ℝ :=
  fun i k => ∫ z, ⟪e i,X z⟫ * ⟪e k,X z⟫ ∂μ

theorem trace_norm (h : Feature μ X R σ) :
    (covMatrix e μ X).trace = ∫ z, ‖X z‖^2 ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, covMatrix, ← sq]
  rw [← integral_finsetSum _ (fun i _ => (h.projection_lp (e i)).integrable_sq)]
  simp_rw [e.sum_sq_inner_right]

omit [IsProbabilityMeasure μ] in
theorem trace_le (h : Feature μ X R σ) : (covMatrix e μ X).trace ≤ j * σ^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, covMatrix, ← sq]
  refine (Finset.sum_le_card_nsmul _ _ (σ^2) (fun i _ => ?_)).trans (by simp)
  simpa only [e.orthonormal.1 i,one_pow,mul_one] using h.variance (e i)

theorem product_trace (h : Feature μ X R σ) (k : Feature μ Y S τ) :
    (∫ z, ⟪X z.1,Y z.2⟫^2 ∂μ.prod μ) =
      (covMatrix e μ X * covMatrix e μ Y).trace := by
  let f (i l : Fin j) (z : Z × Z) :=
    (⟪e i,X z.1⟫ * ⟪e l,X z.1⟫) * (⟪e l,Y z.2⟫ * ⟪e i,Y z.2⟫)
  have hi (i l : Fin j) : Integrable (f i l) (μ.prod μ) :=
    ((h.projection_lp (e i)).integrable_mul (h.projection_lp (e l))).mul_prod
      ((k.projection_lp (e l)).integrable_mul (k.projection_lp (e i)))
  have he (z : Z × Z) : ⟪X z.1,Y z.2⟫^2 = ∑ i, ∑ l, f i l z := by
    rw [← e.sum_inner_mul_inner, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    simp only [f, real_inner_comm (e _) (X _)]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hi i l))]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun l _ => hi i l),Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => integral_prod_mul
    (fun x => ⟪e i,X x⟫ * ⟪e l,X x⟫) (fun y => ⟪e l,Y y⟫ * ⟪e i,Y y⟫)

theorem trace_product_le (h : Feature μ X R σ) (k : Feature μ Y S τ) :
    (covMatrix e μ X * covMatrix e μ Y).trace ≤ τ^2 * (covMatrix e μ X).trace := by
  have hi : Integrable (fun z => ‖X z‖^2) μ := by
    simp_rw [← e.sum_sq_inner_right]
    exact integrable_finsetSum _ fun i _ => (h.projection_lp _).integrable_sq
  rw [← h.product_trace e k,integral_prod _ (h.cross_int k),h.trace_norm e,← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (hi.const_mul _) (.of_forall fun z => k.variance (X z))

include e in
theorem product_second (h : Feature μ X R σ) (k : Feature μ Y S τ) :
    (∫ z, ⟪X z.1,Y z.2⟫^2 ∂μ.prod μ) ≤ τ^2 * (j * σ^2) := by
  rw [h.product_trace e k]
  exact (h.trace_product_le e k).trans
    (mul_le_mul_of_nonneg_left (h.trace_le e) (sq_nonneg _))

include e in
theorem kernel_second (h : Feature μ Y R 1) (k : Feature μ (X-Y) S σ) :
    (∫ z, kernelDifference X Y z.1 z.2 ^ 2 ∂μ.prod μ) ≤
      3 * (j * σ^2 + j * σ^2 + j * σ^4) := by
  let f (z : Z × Z) := ⟪(X-Y) z.1,Y z.2⟫
  let g (z : Z × Z) := ⟪Y z.1,(X-Y) z.2⟫
  let u (z : Z × Z) := ⟪(X-Y) z.1,(X-Y) z.2⟫
  have hi : Integrable (fun z => f z^2 + g z^2 + u z^2) (μ.prod μ) :=
    ((k.cross_int h).add (h.cross_int k)).add (k.cross_int k)
  have hp (z : Z × Z) : (kernelDifference X Y z.1 z.2)^2 ≤ 3*(f z^2+g z^2+u z^2) := by
    rw [kernel_expansion]
    change (f z + g z + u z)^2 ≤ _
    linarith only [sq_nonneg (f z-g z),sq_nonneg (f z-u z),sq_nonneg (g z-u z)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.const_mul 3) (.of_forall hp)).trans ?_
  have hi' : Integrable (fun z => f z^2 + g z^2) (μ.prod μ) :=
    (k.cross_int h).add (h.cross_int k)
  unfold f g at hi'
  unfold f g u
  rw [integral_const_mul,integral_add hi' (k.cross_int k),
    integral_add (k.cross_int h) (h.cross_int k)]
  linarith only [k.product_second e h,h.product_second e k,k.product_second e k]

end
end AHT.Power.Feature
