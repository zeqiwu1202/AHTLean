import AHT.Applications.Design.Coordinates

/-! Uniform tail estimates from the outside option. These bounds do
not require any moment assumptions on the random tastes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Logit

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → I → ℝ} {q x y : I → ℝ}

def cap (n : ℕ) (u : ℝ) := min 1 (exp (-(n:ℝ)+u))

theorem cap_bound (n : ℕ) (u : ℝ) : ‖cap n u‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ cap n u by unfold cap; positivity)]
  exact min_le_left _ _

theorem cap_int {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) :
    Integrable (fun ω => cap n (f ω)) μ :=
  Integrable.of_bound (by unfold cap; fun_prop) 1 (.of_forall fun _ => cap_bound _ _)

theorem cap_zero {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (fun n => ∫ ω, cap n (f ω) ∂μ) atTop (𝓝 0) := by
  have hh (u : ℝ) : Tendsto (fun n : ℕ => cap n u) atTop (𝓝 0) := by
    have hn := (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have he := (tendsto_exp_atBot.comp hn).mul_const (exp u)
    simpa only [min_eq_right zero_le_one,Function.comp_def,cap,exp_add,zero_mul] using
      (tendsto_const_nhds (x := (1:ℝ))).min he
  have hl := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n ω => cap n (f ω))
    (f := fun _ => 0) (fun _ => 1) (fun n => (cap_int hf n).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun _ => cap_bound _ _)
    (.of_forall fun ω => hh (f ω))
  simpa only [integral_zero] using hl

theorem outside_formula (v : I → ℝ) : 1 - ∑ j, share v j = 1 / scale v := by
  simp only [share,← Finset.sum_div]
  have hp := scale_pos v
  field_simp
  unfold scale
  ring

theorem outside_tail (hF : Measurable F) (x : I → ℝ) (i : I) (n : ℕ) (h : (n:ℝ) ≤ x i) :
    1 - ∑ j, market μ F x j ≤ ∫ ω, cap n (-(F ω i)) ∂μ := by
  have hi j := integrable μ hF x j
  have hj : Measurable (fun ω => -(F ω i)) := ((measurable_pi_apply i).comp hF).neg
  have hs : Integrable (fun ω => ∑ j, share (x+F ω) j) μ :=
    integrable_finsetSum _ (fun j _ => hi j)
  have h₁ : (∫ _ : Ω, (1:ℝ) ∂μ) = 1 := by simp
  unfold market
  rw [← integral_finsetSum _ (fun j _ => hi j),← h₁,← integral_sub (integrable_const 1) hs]
  apply integral_mono ((integrable_const (1:ℝ)).sub hs) (cap_int hj _)
  intro ω
  change 1 - ∑ j, share (x+F ω) j ≤ _
  rw [outside_formula]
  apply le_min
  · exact div_le_self zero_le_one (by unfold scale; simp; positivity)
  have ht : exp ((x+F ω) i) ≤ scale (x+F ω) := by
    unfold scale
    exact (Finset.single_le_sum (s := Finset.univ) (f := fun j => exp ((x+F ω) j))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  apply (one_div_le_one_div_of_le (exp_pos _) ht).trans
  rw [one_div,← exp_neg,Pi.add_apply]
  exact exp_le_exp.mpr (by linarith)

theorem inside_tail (hF : Measurable F) (x : I → ℝ) (i : I) (n : ℕ) (h : x i ≤ -(n:ℝ)) :
    market μ F x i ≤ ∫ ω, cap n (F ω i) ∂μ := by
  apply integral_mono (integrable μ hF x i) (cap_int ((measurable_pi_apply i).comp hF) _)
  intro ω
  apply le_min (single_lt _ _).le
  rw [share]
  apply (div_le_self (exp_pos _).le (show 1 ≤ scale (x+F ω) from
    le_add_of_nonneg_right (by positivity))).trans
  exact exp_le_exp.mpr (add_le_add h le_rfl)

theorem universal_upper (hF : Measurable F) {b : ℝ} (hb : 0 < b) :
    ∃ n : ℕ, ∀ x : I → ℝ, b ≤ 1 - ∑ j, market μ F x j → ∀ i, x i < (n:ℝ) := by
  have h (i : I) : ∀ᶠ n : ℕ in atTop, (∫ ω, cap n (-(F ω i)) ∂μ) < b :=
    (cap_zero ((measurable_pi_apply i).comp hF).neg).eventually (gt_mem_nhds hb)
  obtain ⟨n,hn⟩ := (eventually_all.mpr h).exists
  refine ⟨n,fun x hx i => ?_⟩
  by_contra! hi
  exact (hn i).not_ge (hx.trans (outside_tail hF x i n hi))

end AHT.Applications.Design.Logit
