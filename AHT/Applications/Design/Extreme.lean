import AHT.Applications.Design.Choice

/-! Product probabilities for independent extreme-value errors, and
the exact distribution of the maximum after deterministic shifts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Gumbel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Ω → ℝ} {i : I}

def law (x : ℝ) := exp (-exp (-x))

structure Draws (μ : Measure Ω) (e : I → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (e i)
  indep : iIndepFun e μ
  cdf : ∀ i x, μ.real {ω | e i ω ≤ x} = law x

variable {e : I → Ω → ℝ}

omit [DecidableEq I] [IsProbabilityMeasure μ] in
theorem joint (h : Draws μ e) (x : I → ℝ) :
    μ.real {ω | ∀ i, e i ω ≤ x i} = ∏ i, law (x i) := by
  have hh := h.indep.meas_iInter (s := fun i => {ω | e i ω ≤ x i})
    (fun i => ⟨Iic (x i),measurableSet_Iic,rfl⟩)
  rw [measureReal_def,setOf_forall,hh,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => h.cdf i (x i))

omit [DecidableEq I] [IsProbabilityMeasure μ] in
theorem max_law (h : Draws μ e) (v : I → ℝ) (x : ℝ) :
    μ.real {ω | ∀ i, v i + e i ω ≤ x} = exp (-(∑ i, exp (v i))*exp (-x)) := by
  rw [show {ω | ∀ i, v i + e i ω ≤ x} = {ω | ∀ i, e i ω ≤ x - v i} by
    ext ω; simp only [mem_setOf_eq,le_sub_iff_add_le',add_comm],joint h (fun i => x-v i)]
  simp only [law,← Real.exp_sum,Finset.sum_neg_distrib]
  congr 1
  rw [neg_mul,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [← exp_add]; congr 1; ring)

theorem formula (h : ∀ j, Measurable (U j)) (i : I) {D : ℝ → ℝ} {p : ℝ}
    (hF : ∀ t x, μ.real {ω | ∀ j, U j ω + raise i t j ≤ x} =
      exp (-D t*exp (-x)))
    (hp : ∀ t, 0 < D t)
    (hd : HasDerivAt (fun t => log (D t)) p 0) :
    μ.real (choose U i) = p := by
  refine probability h i ?_ hd
  intro t x
  simp_rw [best_le,hF]
  congr 1
  rw [show -(x-(log (D t)-log (D 0))) = (log (D t)-log (D 0)) + (-x) by ring,
    exp_add,exp_sub,exp_log (hp t),exp_log (hp 0)]
  have hn := hp 0
  field_simp

def utilities (v : I → ℝ) (e : I → Ω → ℝ) (i : I) (ω : Ω) := v i+e i ω

def total (v : I → ℝ) (i : I) (t : ℝ) := ∑ j, exp (v j+raise i t j)

theorem total_deriv (v : I → ℝ) (i : I) :
    HasDerivAt (total v i) (exp (v i)) 0 := by
  have hj (j : I) : HasDerivAt (fun t => exp (v j+raise i t j))
      (if j = i then exp (v j) else 0) 0 := by
    by_cases he : j = i
    · subst j
      simpa [raise] using ((hasDerivAt_id' 0).const_add (v i)).exp
    simp only [raise,if_neg he]
    exact hasDerivAt_const _ _
  simpa [total] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j)

theorem logit (h : Draws μ e) (v : I → ℝ) (i : I) :
    μ.real (choose (utilities v e) i) = exp (v i) / ∑ j, exp (v j) := by
  have hp (t : ℝ) : 0 < total v i t :=
    Finset.sum_pos (fun _ _ => exp_pos _) ⟨i,Finset.mem_univ _⟩
  refine formula (fun j => measurable_const.add (h.meas j)) i ?_ hp ?_
  · intro t x
    convert max_law h (fun j => v j + raise i t j) x using 3
    ext ω
    simp only [add_right_comm]
  simpa [total,raise] using (total_deriv v i).log (hp 0).ne'

end AHT.Applications.Design.Gumbel
