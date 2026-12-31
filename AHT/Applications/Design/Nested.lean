import AHT.Applications.Design.Component
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Independence across groups and the composite-error law give the
nested formula, including the probability of the outside option. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Gumbel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
  {e : I → Ω → ℝ} {s : ℝ} {g : I → G}

def inclusive (g : I → G) (s : ℝ) (v : I → ℝ) := ∑ a, (within g s v a)^s

def scores (g : I → G) (s : ℝ) (v : I → ℝ) (e : I → Ω → ℝ) (i : I)
    (u : (G → ℝ) × Ω) := v i + u.1 (g i) + s * e i u.2

variable {ν : G → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]

theorem nested_law (h : Draws μ e) (hs : 0 < s) (hg : Function.Surjective g)
    (hν : ∀ a, Component (ν a) s) (v : I → ℝ) (x : ℝ) :
    ((Measure.pi ν).prod μ).real {u | ∀ i, scores g s v e i u ≤ x} =
      exp (-inclusive g s v * exp (-x)) := by
  have hm : MeasurableSet {u | ∀ i, scores g s v e i u ≤ x} := by
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    have := h.meas i
    exact measurableSet_le (by unfold scores; fun_prop) measurable_const
  rw [fibers hm]
  let H (a : G) (t : ℝ) := exp (-within g s v a * exp ((t-x)/s))
  calc
    _ = ∫ z, ∏ a, H a (z a) ∂Measure.pi ν := by
      apply integral_congr_ae
      exact .of_forall (fun z => conditional h hs g v x z)
    _ = ∏ a, ∫ t, H a t ∂ν a := integral_fintype_prod_eq_prod H
    _ = ∏ a, exp (-(within g s v a)^s*exp (-x)) := by
      exact Finset.prod_congr rfl fun a _ =>
        component_laplace hs (hν a) (within_pos hg s v a) x
    _ = _ := by rw [← Real.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib,inclusive]

variable [DecidableEq I]

def change (v : I → ℝ) (i : I) (t : ℝ) (j : I) := v j + raise i t j

omit [Fintype I] in
theorem change_zero (v : I → ℝ) (i : I) : change v i 0 = v := by ext; simp [change,raise]

omit [Fintype G] in
theorem within_deriv (g : I → G) (s : ℝ) (v : I → ℝ) (i : I) (a : G) :
    HasDerivAt (fun t => within g s (change v i t) a)
      (if g i = a then exp (v i/s)/s else 0) 0 := by
  have hd (j : I) : HasDerivAt (fun t => exp (change v i t j/s))
      (if j = i then exp (v j/s)/s else 0) 0 := by
    by_cases he : j = i
    · subst j
      simpa [change,raise,div_eq_mul_inv] using
        (((hasDerivAt_id' 0).const_add (v i)).div_const s).exp
    simp only [change,raise,if_neg he]
    exact hasDerivAt_const _ _
  simpa [within] using HasDerivAt.fun_sum
    (u := Finset.univ.filter (fun j => g j = a)) (fun j _ => hd j)

theorem inclusive_deriv (hg : Function.Surjective g) (hs : 0 < s) (v : I → ℝ) (i : I) :
    HasDerivAt (fun t => inclusive g s (change v i t))
      (exp (v i/s)*(within g s v (g i))^(s-1)) 0 := by
  have hd (a : G) : HasDerivAt (fun t => within g s (change v i t) a ^ s)
      (if g i = a then exp (v i/s)*(within g s v a)^(s-1) else 0) 0 := by
    convert (within_deriv g s v i a).rpow_const (p := s)
      (.inl (within_pos hg s _ a).ne') using 1
    rw [change_zero]
    split <;> simp [hs.ne']
  simpa [inclusive] using HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hd a)

theorem nested (h : Draws μ e) (hs : 0 < s) (hg : Function.Surjective g)
    (hν : ∀ a, Component (ν a) s) (v : I → ℝ) (i : I) :
    ((Measure.pi ν).prod μ).real (choose (scores g s v e) i) =
      exp (v i/s) * (within g s v (g i))^(s-1) / inclusive g s v := by
  have hp (t : ℝ) : 0 < inclusive g s (change v i t) :=
    Finset.sum_pos (fun a _ => rpow_pos_of_pos (within_pos hg s _ a) s)
      ⟨g i,Finset.mem_univ _⟩
  refine formula ?_ i ?_ hp ?_
  · intro j
    have := h.meas j
    unfold scores
    fun_prop
  · intro t x
    rw [← nested_law h hs hg hν]
    congr 1
    ext u
    simp only [mem_setOf_eq,scores,change,add_right_comm]
  simpa only [change_zero] using (inclusive_deriv hg hs v i).log (hp 0).ne'

end AHT.Applications.Design.Gumbel
