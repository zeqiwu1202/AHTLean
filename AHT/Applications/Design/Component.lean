import AHT.Applications.Design.Extreme

/-! A group shock is independent of the idiosyncratic errors. The
only distributional requirement on it is that the univariate
composite error be standard type-I extreme value. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Gumbel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


theorem fibers {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {S : Set (A × Ω)} (h : MeasurableSet S) :
    (ν.prod μ).real S = ∫ z, μ.real (Prod.mk z ⁻¹' S) ∂ν := by
  rw [← integral_indicator_one h,integral_prod (S.indicator 1)
    ((integrable_const (1:ℝ)).indicator h)]
  apply integral_congr_ae
  filter_upwards with z
  have hm : Measurable (Prod.mk z : Ω → A × Ω) := measurable_const.prodMk measurable_id
  rw [← integral_indicator_one (h.preimage hm)]
  rfl

def Component (ν : Measure ℝ) (s : ℝ) : Prop :=
  ∀ x : ℝ, (∫ z, law ((x-z)/s) ∂ν) = law x

theorem component_of_law {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {e : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hm : Measurable e)
    (he : ∀ x, μ.real {ω | e ω ≤ x} = law x)
    (h : ∀ x, (ν.prod μ).real {u | u.1 + s*e u.2 ≤ x} = law x) : Component ν s := by
  intro x
  rw [← h x,fibers (measurableSet_le (by fun_prop) measurable_const)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← he]
  congr 1
  ext ω
  simp only [mem_preimage,mem_setOf_eq,le_div_iff₀ hs]
  constructor <;> intro <;> linarith

theorem component_laplace {ν : Measure ℝ} {s D : ℝ} (hs : 0 < s)
    (hν : Component ν s) (hD : 0 < D) (x : ℝ) :
    (∫ z, exp (-D*exp ((z-x)/s)) ∂ν) = exp (-(D^s)*exp (-x)) := by
  calc
    _ = ∫ z, law (((x-s*log D)-z)/s) ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      rw [law,show -((x-s*log D-z)/s) = log D + (z-x)/s by field_simp; ring,
        exp_add,exp_log hD,neg_mul]
    _ = law (x-s*log D) := hν _
    _ = _ := by
      rw [law,show -(x-s*log D) = log D*s+(-x) by ring,exp_add,
        ← Real.rpow_def_of_pos hD,neg_mul]

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
  {e : I → Ω → ℝ} {s : ℝ} {g : I → G}

def within (g : I → G) (s : ℝ) (v : I → ℝ) (a : G) :=
  ∑ i with g i = a, exp (v i / s)

omit [Fintype G] in
theorem within_pos (h : Function.Surjective g) (s : ℝ) (v : I → ℝ) (a : G) :
    0 < within g s v a := by
  obtain ⟨j,hj⟩ := h a
  exact Finset.sum_pos (fun _ _ => exp_pos _)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩

omit [IsProbabilityMeasure μ] in
theorem conditional (h : Draws μ e) (hs : 0 < s) (g : I → G)
    (v : I → ℝ) (x : ℝ) (z : G → ℝ) :
    μ.real {ω | ∀ i, v i + z (g i)+s*e i ω ≤ x} =
      ∏ a, exp (-within g s v a*exp ((z a-x)/s)) := by
  rw [show {ω | ∀ i, v i + z (g i)+s*e i ω ≤ x} =
      {ω | ∀ i, e i ω ≤ (x-v i-z (g i))/s} by
        ext ω
        simp only [mem_setOf_eq,le_div_iff₀ hs]
        exact ⟨fun h i => by linarith [h i],fun h i => by linarith [h i]⟩]
  rw [joint h (fun i => (x-v i-z (g i))/s),← Finset.prod_fiberwise _ g]
  apply Finset.prod_congr rfl
  intro a _
  simp only [law,← Real.exp_sum,Finset.sum_neg_distrib,within,neg_mul,Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2,← exp_add]
  congr 1
  ring

end AHT.Applications.Design.Gumbel
