import AHT.Motivation.Limit

/-! Mean and variance of a component of the unscaled sample moment. -/
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Motivation
open Size
variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ] {h : H}
    {j : ℕ} {b : W → EuclideanSpace ℝ (Fin j)} {G J : ℝ}

theorem component (p : Projected D μ b G J) (hz : D.moment μ h = 0)
    (u : E j) (hu : ‖u‖ = 1) (n : ℕ) :
    (∫ z, ⟪u,empirical D b h n z⟫ ∂sample μ n) = 0 ∧
    Var[fun z => ⟪u,empirical D b h n z⟫; sample μ n] = weight D.τ / n := by
  let f (z : Z) := D.score h z * ⟪u,b (D.w z)⟫
  have hf : Measurable f := (D.score_meas h).mul ((p.direction u).mono D.info_le le_rfl)
  have hL : MemLp f 2 μ := by
    refine MemLp.of_bound hf.aestronglyMeasurable G (.of_forall fun z => ?_)
    simp only [f,Real.norm_eq_abs,abs_mul]
    simpa [hu] using (mul_le_of_le_one_left (abs_nonneg _) (D.score_bound h z)).trans
      (p.direction_bound u z)
  have he : μ[f] = 0 := null_weighted hz (p.direction u) (p.direction_int u)
  have hs : Var[f; μ] = weight D.τ := by
    rw [variance_eq_sub hL,he]
    have hi : Integrable (fun z => ⟪u,b (D.w z)⟫ ^ 2) μ := (p.direction_sq u).integrable_sq
    simp only [f,Pi.pow_def,mul_pow, null_square hz ((p.direction u).pow_const 2) hi,
      p.direction_sq_eq,hu,one_pow,mul_one,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,weight]
  let Y (i : Fin n) (z : Fin n → Z) := f (z i)
  have hi (i : Fin n) : MeasurePreserving (Function.eval i) (sample μ n) μ :=
    measurePreserving_eval _ i
  have e : (fun z => ⟪u,empirical D b h n z⟫) =
      (fun z => (n:ℝ)⁻¹ * (∑ i, Y i) z) := by
    ext z
    simp [empirical,real_inner_smul_right,inner_sum,Y,f]
  rw [e,integral_const_mul,variance_const_mul]
  constructor
  · have ht : ∀ i, Integrable (Y i) (sample μ n) :=
      fun i => (hi i).integrable_comp_of_integrable (hL.integrable (by simp))
    have h0 (i : Fin n) : (∫ z, Y i z ∂sample μ n) = 0 := by
      change ∫ z, f (Function.eval i z) ∂sample μ n = _
      rw [← integral_map (hi i).measurable.aemeasurable hf.aestronglyMeasurable,(hi i).map_eq,he]
    simp only [Finset.sum_apply,integral_finsetSum _ (fun i _ => ht i),h0,
      Finset.sum_const_zero,mul_zero]
  · have v := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hL)
    change Var[∑ i, Y i; sample μ n] = _ at v
    rw [v]
    simp only [hs, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases hn : (n:ℝ) = 0
    · simp [hn]
    field_simp

end AHT.Motivation
