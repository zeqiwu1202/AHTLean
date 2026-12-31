import AHT.Applications.Design.Symmetric

/-! Finite mixed logit demand with a normalized outside good. The index
vector is unique on the observed range, for arbitrary measurable random
coefficient terms common to the two candidate index vectors. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Logit
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → I → ℝ}

def scale (v : I → ℝ) := 1 + ∑ j, exp (v j)
def share (v : I → ℝ) (i : I) := exp (v i) / scale v

theorem scale_pos (v : I → ℝ) : 0 < scale v := by unfold scale; positivity
theorem positive (v : I → ℝ) (i : I) : 0 < share v i := div_pos (exp_pos _) (scale_pos v)

theorem sum_lt (v : I → ℝ) : ∑ j, share v j < 1 := by
  simp only [share,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_lt_one (scale_pos v)).mpr (lt_add_of_pos_left _ one_pos)

theorem single_lt (v : I → ℝ) (i : I) : share v i < 1 :=
  (Finset.single_le_sum (s := Finset.univ) (f := share v) (fun j _ => (positive v j).le)
    (Finset.mem_univ i)).trans_lt (sum_lt v)

theorem stronger {x y : I → ℝ} {i : I} (hi : x i < y i)
    (hm : ∀ j, y j-x j ≤ y i-x i) (z : I → ℝ) :
    share (x+z) i < share (y+z) i := by
  let a := exp (y i-x i)
  have ha : 1 < a := one_lt_exp_iff.mpr (sub_pos.mpr hi)
  have he : scale (y+z) < a * scale (x+z) := by
    rw [scale,scale,mul_add,mul_one,Finset.mul_sum]
    apply add_lt_add_of_lt_of_le ha
    refine Finset.sum_le_sum fun j _ => ?_
    rw [show a = exp (y i-x i) from rfl,← exp_add]
    apply exp_le_exp.mpr
    simp only [Pi.add_apply]
    linarith [hm j]
  have he' : exp ((y+z) i) = exp ((x+z) i)*a := by
    rw [show a = exp (y i-x i) from rfl,← exp_add]
    congr 1
    simp only [Pi.add_apply]; ring
  rw [share,share,div_lt_div_iff₀ (scale_pos _) (scale_pos _),he',mul_assoc]
  exact mul_lt_mul_of_pos_left he (exp_pos _)

theorem integral_strict {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ a, u a < v a) : (∫ a, u a ∂μ) < ∫ a, v a ∂μ := by
  rw [← sub_pos,← integral_sub hv hu]
  have he : Function.support (fun a => v a - u a) = univ :=
    eq_univ_of_forall fun a => (sub_pos.mpr (h a)).ne'
  apply (integral_pos_iff_support_of_nonneg (fun a => (sub_pos.mpr (h a)).le) (hv.sub hu)).mpr
  rw [he]
  simp

def market (μ : Measure Ω) (F : Ω → I → ℝ) (x : I → ℝ) (i : I) :=
  ∫ a, share (x+F a) i ∂μ

variable (μ)
theorem integrable (hF : Measurable F) (x : I → ℝ) (i : I) :
    Integrable (fun a => share (x+F a) i) μ := by
  have hc : Continuous (fun v : I → ℝ => share (x+v) i) := by
    unfold share
    exact (by fun_prop : Continuous (fun v : I → ℝ => exp ((x+v) i))).div
      (by unfold scale; fun_prop) (fun _ => (scale_pos _).ne')
  refine Integrable.of_bound (hc.measurable.comp hF).aestronglyMeasurable 1 ?_
  exact .of_forall fun a => (Real.norm_of_nonneg (positive _ _).le).trans_le (single_lt _ _).le

theorem properties (hF : Measurable F) (x : I → ℝ) :
    (∀ j, 0 < market μ F x j) ∧ ∑ j, market μ F x j < 1 := by
  constructor
  · intro j
    simpa only [integral_zero,market] using
      integral_strict (integrable_const 0) (integrable μ hF x j) (fun a => positive _ _)
  · have h := integral_strict (integrable_finsetSum Finset.univ
      (fun j _ => integrable μ hF x j)) (integrable_const 1) (fun a => sum_lt _)
    rw [integral_finsetSum _ (fun j _ => integrable μ hF x j)] at h
    simpa [market] using h

theorem inverse (hF : Measurable F) : Function.Injective (market μ F) := by
  have le {x y : I → ℝ} (he : market μ F x = market μ F y) : y ≤ x := by
    intro i
    by_contra! hi
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => y k - x k)
      ⟨i,Finset.mem_univ i⟩
    have hm (k : I) : y k-x k ≤ y j-x j := hj k (Finset.mem_univ k)
    have h : market μ F x j < market μ F y j := integral_strict (integrable μ hF x j)
      (integrable μ hF y j) (fun a => stronger (by linarith [hm i]) hm (F a))
    exact (congrFun he j).not_lt h
  exact fun _ _ h => le_antisymm (le h.symm) (le h)

end Logit
end AHT.Applications.Design
