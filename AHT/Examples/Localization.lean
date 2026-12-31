import AHT.Examples.Frequencies

/-! # Uniform estimate for the localized high and low frequency sum -/

open MeasureTheory Real Module
noncomputable section
namespace AHT.Examples.Fourier

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {F : X → ℂ} {γ p δ C K : ℝ}

theorem low_integrable (hp : 0 ≤ p) (hd : 0 < δ)
    (hm : AEStronglyMeasurable F μ) (hF : Integrable (energy p F) μ) :
    IntegrableOn (fun x => δ * ‖x‖ * ‖F x‖) {x : X | δ * ‖x‖ ≤ 1} μ := by
  let S := {x : X | δ * ‖x‖ ≤ 1}
  have hS : MeasurableSet S := measurableSet_le (measurable_const.mul (by fun_prop)) measurable_const
  have h : μ S < ⊤ := by
    apply lt_of_le_of_lt _ ((isCompact_closedBall (0:X) (1 / δ)).measure_lt_top (μ := μ))
    apply measure_mono
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀' hd]
    exact hx
  have hi : Integrable (fun _ : X => (1:ℝ)) (μ.restrict S) :=
    integrableOn_const h.ne
  refine (hi.add hF.integrableOn).mono'
    ((aestronglyMeasurable_const.mul continuous_norm.aestronglyMeasurable).mul
      hm.norm.restrict) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) hx).trans
  have h2 : ‖F x‖^2 ≤ energy p F x := le_mul_of_one_le_left (sq_nonneg _)
    (one_le_rpow (by simp) hp)
  change ‖F x‖ ≤ 1 + energy p F x
  nlinarith [sq_nonneg (‖F x‖ - 1)]

def scaled (μ : Measure X) (p δ : ℝ) (F : X → ℂ) :=
  δ ^ (-(finrank ℝ X:ℝ)) * (∫ x in {x : X | 1 < δ * ‖x‖},
    (1 + δ ^ 2 * ‖x‖ ^ 2) ^ p * ‖F x‖ ^ 2 ∂μ)

def localConstant (μ : Measure X) (p γ C K : ℝ) :=
  K * (√((2:ℝ)^p) * C + C * √(∫ x, weight γ p x ^ 2 ∂μ))

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] [NormedSpace ℝ B] in
theorem high_norm (hp : 0 ≤ p)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hF : Integrable (energy p F) μ) (hb : (∫ x, energy p F x ∂μ) ≤ C^2)
    {u : B} (hu : ‖u‖^2 = scaled μ p δ F) :
    ‖u‖ ≤ √((2:ℝ)^p) * C * δ^(p-(finrank ℝ X:ℝ)/2) := by
  have h := high hp hd (finrank ℝ X) hF
  have hh : ‖u‖^2 ≤ (√((2:ℝ)^p) * C * δ^(p-(finrank ℝ X:ℝ)/2))^2 := by
    rw [hu]
    apply h.trans
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← rpow_mul_natCast hd.le]
    rw [mul_right_comm ((2:ℝ)^p) (C^2)]
    apply mul_le_mul _ hb (integral_nonneg fun x => by unfold energy; positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    exact le_of_eq (congrArg (fun z : ℝ => δ^z) (by ring))
  exact le_of_sq_le_sq hh (by positivity)

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] [NormedSpace ℝ B] in
theorem high_part (hp : 0 ≤ p) (hγ : γ < p - (finrank ℝ X : ℝ)/2)
    (hd : 0 < δ) (h1 : δ ≤ 1) (hc : 0 ≤ C)
    (hF : Integrable (energy p F) μ) (hb : (∫ x, energy p F x ∂μ) ≤ C^2)
    {u : B} (hu : ‖u‖^2 = scaled μ p δ F) :
    ‖u‖ ≤ √((2:ℝ)^p) * C * δ^γ := by
  exact (high_norm hp hd hc hF hb hu).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hd h1 hγ.le) (by positivity))

def lowPart (μ : Measure X) (δ : ℝ) (b : X → B) :=
  ∫ x in {x : X | δ * ‖x‖ ≤ 1}, b x ∂μ

/-- u is the high frequency part after rescaling. T sends h to
χ(h − h(0)). The atom b(x) includes the Fourier coefficient at x. -/
theorem local_norm (hp : 0 ≤ p) (hg : 0 < γ) (hγ : γ < p - (finrank ℝ X : ℝ)/2)
    (hg1 : γ ≤ 1) (hd : 0 < δ) (h1 : δ ≤ 1) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hm : AEStronglyMeasurable F μ) (hF : Integrable (energy p F) μ)
    (hb : (∫ x, energy p F x ∂μ) ≤ C^2) {u : B} (hu : ‖u‖^2 = scaled μ p δ F)
    {T : B →L[ℝ] B} (ht : ‖T‖ ≤ K)
    {b : X → B} (hχ : ∀ x, δ * ‖x‖ ≤ 1 → ‖b x‖ ≤ K * (δ * ‖x‖ * ‖F x‖)) :
    ‖T u + lowPart μ δ b‖ ≤ localConstant μ p γ C K * δ^γ := by
  have hS : MeasurableSet {x : X | δ * ‖x‖ ≤ 1} :=
    measurableSet_le (measurable_const.mul (by fun_prop)) measurable_const
  have hL := norm_integral_le_of_norm_le (f := b)
    ((low_integrable hp hd hm hF).const_mul K)
    (by filter_upwards [ae_restrict_mem hS] with x hx using hχ x hx)
  rw [integral_const_mul] at hL
  have hL' := hL.trans (mul_le_mul_of_nonneg_left (low hγ hg hg1 hd hm hF) hk)
  have hb' : √(∫ x, energy p F x ∂μ) ≤ C := (sqrt_le_sqrt hb).trans (sqrt_sq hc).le
  have hH := (T.le_of_opNorm_le ht u).trans
    (mul_le_mul_of_nonneg_left (high_part hp hγ hd h1 hc hF hb hu) hk)
  unfold localConstant lowPart
  apply (norm_add_le _ _).trans
  apply (add_le_add hH hL').trans
  apply le_trans _ (le_of_eq (show K * (√((2:ℝ)^p) * C * δ^γ) +
    K * (δ^γ * (C * √(∫ x, weight γ p x ^ 2 ∂μ))) = _ by ring))
  gcongr

end AHT.Examples.Fourier
