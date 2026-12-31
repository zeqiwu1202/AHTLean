import AHT.Power.GineNickl

/-!
# Centered vector functions and canonical kernels

The kernel increment consists of two mixed products and one quadratic
increment. Factor the weighted expectations under the product law.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {μ : Measure Z} [IsProbabilityMeasure μ]
  {X Y : Z → E} {R S σ τ : ℝ}

structure Feature (μ : Measure Z) (X : Z → E) (R σ : ℝ) : Prop where
  meas : StronglyMeasurable X
  centered : ∫ z, X z ∂μ = 0
  bound : ∀ z, ‖X z‖ ≤ R
  variance : ∀ v, ∫ z, ⟪v,X z⟫^2 ∂μ ≤ σ^2 * ‖v‖^2
  nonneg : 0 ≤ R ∧ 0 ≤ σ

namespace Feature

theorem int (h : Feature μ X R σ) : Integrable X μ :=
  (integrable_const R).mono' h.meas.aestronglyMeasurable (.of_forall h.bound)

theorem projection_lp (h : Feature μ X R σ) (v : E) : MemLp (fun z => ⟪v,X z⟫) 2 μ := by
  have hm : StronglyMeasurable (fun z => ⟪v,X z⟫) := stronglyMeasurable_const.inner h.meas
  refine MemLp.of_bound hm.aestronglyMeasurable (‖v‖ * R) (.of_forall fun z => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.bound z) (norm_nonneg _))

theorem cross_int (h : Feature μ X R σ) (k : Feature μ Y S τ) :
    Integrable (fun z : Z × Z => ⟪X z.1,Y z.2⟫^2) (μ.prod μ) := by
  have hm : StronglyMeasurable (fun z : Z × Z => ⟪X z.1,Y z.2⟫) :=
    (h.meas.comp_measurable measurable_fst).inner (k.meas.comp_measurable measurable_snd)
  refine (integrable_const ((R*S)^2)).mono'
    (hm.pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h.bound _) (k.bound _) (norm_nonneg _) h.nonneg.1)) _

theorem cross_second (h : Feature μ X R σ) (k : Feature μ Y S τ) :
    ∫ z, ⟪X z.1,Y z.2⟫^2 ∂μ.prod μ ≤ τ^2 * R^2 := by
  rw [integral_prod _ (h.cross_int k)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (integrable_const (τ^2 * R^2)) (.of_forall fun z => ?_)).trans (by simp)
  exact (k.variance (X z)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h.bound z) _) (sq_nonneg _))

theorem weighted_int (h : Feature μ X R σ) {a : Z → ℝ} (ha : MemLp a 2 μ) :
    Integrable (fun z => a z • X z) μ :=
  (ha.integrable (by norm_num)).smul_bdd R h.meas.aestronglyMeasurable (.of_forall h.bound)

variable [CompleteSpace E]

theorem test_norm (h : Feature μ X R σ) {a : Z → ℝ} (ha : MemLp a 2 μ)
    (ha' : ∫ z, (a z)^2 ∂μ ≤ 1) : ‖∫ z, a z • X z ∂μ‖ ≤ σ := by
  let v := ∫ z, a z • X z ∂μ
  have he : ‖v‖^2 = ∫ z, a z * ⟪v,X z⟫ ∂μ := by
    have ht := integral_inner (𝕜 := ℝ) (h.weighted_int ha) v
    simp only [real_inner_smul_right] at ht
    rw [← real_inner_self_eq_norm_sq]
    exact ht.symm
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using ha : MemLp a (ENNReal.ofReal 2) μ)
    (by simpa using h.projection_lp v : MemLp (fun z => ⟪v,X z⟫) (ENNReal.ofReal 2) μ)
  simp only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at hc
  have hσ := h.nonneg.2
  have h₂ : ‖v‖ ^ 2 ≤ σ * ‖v‖ := by
    rw [he]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    simp only [abs_mul]
    have hu := Real.sqrt_le_sqrt (h.variance v)
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hσ,Real.sqrt_sq (norm_nonneg _)] at hu
    exact hc.trans ((mul_le_mul (Real.sqrt_le_sqrt ha') hu (by positivity)
      (by positivity)).trans (by simp))
  change ‖v‖ ≤ σ
  nlinarith [norm_nonneg v]

theorem cross_test (h : Feature μ X R σ) (k : Feature μ Y S τ)
    {a b : Z → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, ∫ y, a x * b y * ⟪X x,Y y⟫ ∂μ ∂μ) =
      ⟪∫ x, a x • X x ∂μ,∫ y, b y • Y y ∂μ⟫ := by
  have he (x y : Z) : a x * b y * ⟪X x,Y y⟫ = ⟪a x • X x, b y • Y y⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]
  simp_rw [he,integral_inner (k.weighted_int hb)]
  rw [real_inner_comm (∫ y, b y • Y y ∂μ)]
  simp_rw [real_inner_comm (∫ y, b y • Y y ∂μ) (a _ • X _)]
  exact integral_inner (h.weighted_int ha) _

theorem cross_test_int (h : Feature μ X R σ) (k : Feature μ Y S τ)
    {a b : Z → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => ∫ y, a x * b y * ⟪X x,Y y⟫ ∂μ) μ := by
  have he (x y : Z) : a x * b y * ⟪X x,Y y⟫ = ⟪a x • X x,b y • Y y⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]
  simp_rw [he,integral_inner (k.weighted_int hb)]
  exact (h.weighted_int ha).inner_const _

omit [CompleteSpace E] in
theorem test_section_int (k : Feature μ Y S τ) {b : Z → ℝ} (hb : MemLp b 2 μ)
    (v : E) (a : ℝ) : Integrable (fun y => a * b y * ⟪v,Y y⟫) μ := by
  simp_rw [mul_assoc]
  exact (hb.integrable_mul (k.projection_lp v)).const_mul a

end Feature

def kernelDifference (X Y : Z → E) (x y : Z) := ⟪X x,X y⟫ - ⟪Y x,Y y⟫

omit [MeasurableSpace Z] in
theorem kernel_expansion (X Y : Z → E) (x y : Z) :
    kernelDifference X Y x y =
      ⟪(X-Y) x,Y y⟫ + ⟪Y x,(X-Y) y⟫ + ⟪(X-Y) x,(X-Y) y⟫ := by
  simp only [kernelDifference,Pi.sub_apply,inner_sub_left,inner_sub_right]
  ring

omit [MeasurableSpace Z] in
theorem kernel_difference_cross (X Y : Z → E) (x y : Z) :
    kernelDifference X Y x y = ⟪X x,(X-Y) y⟫ + ⟪(X-Y) x,Y y⟫ := by
  rw [kernel_expansion,add_assoc,← inner_add_left,Pi.sub_apply,add_comm (Y x),sub_add_cancel,add_comm]

theorem integral_sq_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun z => (f z)^2) P)
    (hg : Integrable (fun z => (g z)^2) P) :
    ∫ z, (f z + g z)^2 ∂P ≤ 2 * ((∫ z, (f z)^2 ∂P) + ∫ z, (g z)^2 ∂P) := by
  have hi : Integrable (fun z => (f z)^2 + (g z)^2) P := hf.add hg
  rw [← integral_add hf hg, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _) (.of_forall fun z => by dsimp only; nlinarith [sq_nonneg (f z-g z)])

variable [CompleteSpace E]

theorem kernel_bounds {Q : ℝ} (hX : Feature μ X R 1) (hY : Feature μ Y R 1)
    (hd : Feature μ (X-Y) S σ) (hQ : σ ≤ Q)
    (hsec : (∫ z, kernelDifference X Y z.1 z.2 ^ 2 ∂μ.prod μ) ≤ (2*R*Q)^2) :
    KernelBounds μ (kernelDifference X Y) (2*R^2) (2*R) (2*R*Q) (2*Q) := by
  have hr := hX.nonneg.1
  have hs := hd.nonneg.2
  have hq := hs.trans hQ
  refine ⟨⟨by positivity,by positivity,by positivity,by positivity⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have hm (W : Z → E) (hw : StronglyMeasurable W) :
        StronglyMeasurable (fun z : Z × Z => ⟪W z.1,W z.2⟫) :=
      (hw.comp_measurable measurable_fst).inner (hw.comp_measurable measurable_snd)
    exact ((hm _ hX.meas).sub (hm _ hY.meas)).measurable
  · intro x y
    rw [kernelDifference,kernelDifference,real_inner_comm (X y),real_inner_comm (Y y)]
  · intro x
    unfold kernelDifference
    rw [integral_sub (hX.int.const_inner (X x)) (hY.int.const_inner (Y x)),integral_inner hX.int,
      integral_inner hY.int,hX.centered,hY.centered,inner_zero_right,inner_zero_right,sub_zero]
  · intro x y
    rw [two_mul,sq]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hX.bound x) (hX.bound y) (norm_nonneg _) hr))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hY.bound x) (hY.bound y) (norm_nonneg _) hr)))
  · intro x
    have hy : Integrable (fun y => (-⟪Y x,Y y⟫)^2) μ := by
      simp only [neg_sq]
      exact (hY.projection_lp (Y x)).integrable_sq
    have he := integral_sq_two (f := fun y => ⟪X x,X y⟫) (g := fun y => -⟪Y x,Y y⟫)
      (hX.projection_lp (X x)).integrable_sq hy
    simp only [neg_sq,← sub_eq_add_neg] at he
    refine he.trans ?_
    nlinarith [hX.variance (X x),hY.variance (Y x),
      pow_le_pow_left₀ (norm_nonneg _) (hX.bound x) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hY.bound x) 2]
  · exact hsec
  · intro a b ha hb ha' hb'
    simp_rw [kernel_difference_cross,mul_add]
    have he (x : Z) := integral_add (hd.test_section_int hb (X x) (a x))
      (hY.test_section_int hb ((X-Y) x) (a x))
    simp_rw [he]
    rw [integral_add (hX.cross_test_int hd ha hb) (hd.cross_test_int hY ha hb),
      hX.cross_test hd ha hb,hd.cross_test hY ha hb]
    refine (abs_add_le _ _).trans ?_
    have h₁ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hX.test_norm ha ha') (hd.test_norm hb hb') (norm_nonneg _) zero_le_one)
    have h₂ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hd.test_norm ha ha') (hY.test_norm hb hb') (norm_nonneg _) hs)
    linarith

end
end AHT.Power
