import AHT.Raw.Prefix

/-! Step 1. The concentration argument uses empirical Gram matrices.
The test uses the adjusted matrix and takes its retained block afterwards. -/
noncomputable section
open AHT.Spectral AHT.Power.MatrixOps ContinuousLinearMap
namespace AHT.Raw.Ridge
variable {F R : Type*} [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]
    (ι : R →ₗᵢ[ℝ] F) (G : F →L[ℝ] F) (t : ℝ)

theorem shift :
    block ι (G + t • (1 : F →L[ℝ] F)) = block ι G + t • (1 : R →L[ℝ] R) := by
  ext x
  change analysisMap ι (G (ι x) + t • (ι x)) = analysisMap ι (G (ι x)) + t • x
  rw [map_add, map_smul, analysis_synth]

omit [FiniteDimensional ℝ F] in
theorem shifted_injective (hg : G.IsPositive) (ht : 0 < t) :
    Function.Injective (G + t • (1 : F →L[ℝ] F)) := by
  intro x y he
  by_contra hne
  have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hz : (G + t • (1 : F →L[ℝ] F)) (x-y) = 0 := by rw [map_sub,he,sub_self]
  have hu := congrArg (fun v => inner ℝ v (x-y)) hz
  simp only [add_apply,smul_apply,one_apply,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_zero_left] at hu
  linarith [hg.inner_nonneg_left (x-y),mul_pos ht (sq_pos_of_pos hn)]

/-- The example in the Step 1 footnote, exactly as a real number. -/
def amount : ℝ := 1 / 100000000

theorem amount_pos : 0 < amount := by norm_num [amount]

open Classical in
def adjust (G : F →L[ℝ] F) := if Function.Injective G then G else G + amount • (1 : F →L[ℝ] F)

omit [FiniteDimensional ℝ F] in
theorem unchanged (h : Function.Injective G) : adjust G = G := if_pos h

omit [FiniteDimensional ℝ F] in
theorem singular (h : ¬ Function.Injective G) :
    adjust G = G + amount • (1 : F →L[ℝ] F) := if_neg h

omit [FiniteDimensional ℝ F] in
theorem positive (h : G.IsPositive) : (adjust G).IsPositive := by
  unfold adjust
  split
  · exact h
  · exact h.add (isPositive_one.smul_of_nonneg amount_pos.le)

omit [FiniteDimensional ℝ F] in
theorem regular (h : G.IsPositive) : Function.Injective (adjust G) := by
  unfold adjust
  split
  · assumption
  · exact shifted_injective G amount h amount_pos

theorem shared (h : ¬ Function.Injective G) :
    block ι (adjust G) = block ι G + amount • (1 : R →L[ℝ] R) := by
  rw [singular G h,shift]

theorem measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → F →L[ℝ] F} (ha : Measurable A) :
    Measurable (fun z => adjust (A z)) := by
  classical
  exact Measurable.ite (measurable_injective ha) ha (ha.add measurable_const)

end AHT.Raw.Ridge
