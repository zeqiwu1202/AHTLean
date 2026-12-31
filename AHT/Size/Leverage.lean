import AHT.Size.RowMoments

/-! # The weighted diagonal at the comparator and the restricted fit -/

open MeasureTheory Real ContinuousLinearMap Finset
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}
  {r : Row H X W Z n} {g : Grid} {i : ℕ} {B C : ℝ}

/-- Population diagonal weight before division by J. -/
def Row.leverage (r : Row H X W Z n) (i : ℕ) (x : Z) :=
  ‖(r.slot i).A ((r.slot i).z (r.D.w x))‖ ^ 2

def Row.weighted (r : Row H X W Z n) (i : ℕ) (h : H) :=
  ∫ x, r.D.score h x * r.leverage i x ∂r.P

def Row.empWeighted (r : Row H X W Z n) (i : ℕ) (h : H) (ω : Space Z n) :=
  Restricted.empirical (fun k => r.D.score h (ω k).1 * r.leverage i (ω k).1)

namespace Row.Valid

theorem leverage_bound (a : r.Valid g i B C) (x : Z) :
    |r.leverage i x| ≤ B * (g.law n i).s ^ 2 := by
  rw [leverage, abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (a.projected.bounded _) _).trans a.envelope

theorem leverage_fourth (a : r.Valid g i B C) :
    MemLp (r.leverage i) 2 r.P ∧
    (∫ x, (r.leverage i x)^2 ∂r.P) ≤ (B * (g.law n i).s^2) * (g.law n i).s^2 ∧
    (g.law n i).s^2 ≤ B * (g.law n i).s^2 := by
  let M := B * (g.law n i).s^2
  have hm : Measurable[r.D.info] (r.leverage i) :=
    (show Measurable (fun y : Coords (r.slot i).J => ‖y‖ ^ 2) by fun_prop).comp a.projected.info
  have h₂ : MemLp (r.leverage i) 2 r.P :=
    (memLp_const M).mono' (hm.mono r.D.info_le le_rfl).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact a.leverage_bound x)
  have ht : (∫ x, r.leverage i x ∂r.P) = (g.law n i).s^2 := a.projected.trace
  have hx (x : Z) : r.leverage i x ≤ M := (le_abs_self _).trans (a.leverage_bound x)
  have hi := h₂.integrable (by norm_num)
  refine ⟨h₂,?_,?_⟩
  · have hu := integral_mono h₂.integrable_sq (hi.const_mul M)
      (fun x => show r.leverage i x ^ 2 ≤ M * r.leverage i x by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hx x) (sq_nonneg _))
    rwa [integral_const_mul,ht] at hu
  · simpa only [ht,integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const M) hx

theorem population (a : r.Valid g i B C) (h : H) :
    |r.weighted i h| ≤ B * (g.law n i).s ^ 2 * ‖r.D.moment r.P h‖ := by
  obtain ⟨hl,h4,htr⟩ := a.leverage_fourth
  let y := hl.toLp _
  have hm : Measurable[r.D.info] (r.leverage i) :=
    (show Measurable (fun y : Coords (r.slot i).J => ‖y‖ ^ 2) by fun_prop).comp a.projected.info
  have hy : ‖y‖^2 = ∫ x, r.leverage i x ^ 2 ∂r.P := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with x hx
    change y x = _ at hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hM := (sq_nonneg _).trans htr
  have hb : ‖y‖ ≤ B * (g.law n i).s^2 :=
    le_of_sq_le_sq (hy.le.trans (h4.trans (by rw [sq (B * _)]; gcongr))) hM
  have he : r.weighted i h = ⟪r.D.moment r.P h,y⟫ := by
    rw [weighted, score_weighted hm (hl.integrable (by norm_num)),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with x hx
    change y x = _ at hx
    rw [hx,Real.inner_apply,mul_comm]
  rw [he, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem leverage_error (a : r.Valid g i B C) (ω : Space Z n)
    (hg : ω ∈ (r.split g C).good i) (x : Z) :
    |‖(r.slot i).B ω ((r.slot i).z (r.D.w x))‖ ^ 2 - r.leverage i x| ≤
      (r.slot i).d * (B * (g.law n i).s ^ 2) := by
  have hm := Transfer.quad_bound ((r.slot i).z (r.D.w x))
    (D := (adjoint ((r.slot i).B ω)).comp ((r.slot i).B ω) -
      (adjoint (r.slot i).A).comp (r.slot i).A) (d := (r.slot i).d) hg
  simp only [ContinuousLinearMap.sub_apply, comp_apply, inner_sub_right, adjoint_inner_right,
    real_inner_self_eq_norm_sq] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (a.bounded _) _).trans a.envelope) a.d)

end Row.Valid

theorem weighted_center (r : Row H X W Z n) (i : ℕ) (ω : Space Z n) (h : H) :
    |Restricted.empirical (fun k => r.leverage i (ω k).1 *
      (r.D.score r.hₙ (ω k).1 ^ 2 - r.D.score h (ω k).1 ^ 2))| ≤
      |r.empWeighted i r.hₙ ω| + |r.empWeighted i h ω| := by
  have ht : |1 - 2 * r.D.τ| ≤ 1 :=
    abs_le.mpr ⟨by linarith [r.D.level.2], by linarith [r.D.level.1]⟩
  rw [Restricted.centering _ _ _ r.D.τ 0 (fun _ => score_binary _ _ _)
    (fun _ => score_binary _ _ _), mul_zero, zero_add, sub_zero, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ?_
  simp only [Row.empWeighted, Restricted.empirical, sub_mul, mul_comm (r.leverage i _),
    sum_sub_distrib, sub_div]
  exact abs_sub _ _

namespace Row.Valid

theorem diagonal (a : r.Valid g i B C) (hn : 0 < n) (ω : Space Z n)
    (hg : ω ∈ (r.split g C).good i) :
    (r.split g C).diagonal i ω ≤ (|r.empWeighted i r.hₙ ω| +
      |r.empWeighted i ((r.slot i).fit ω) ω| + (r.slot i).d * (B * (g.law n i).s^2)) /
        (weight r.D.τ * (g.law n i).s) := by
  let w := weight r.D.τ * (g.law n i).s
  let y := (r.slot i).fit ω
  let z := fun k : Fin n => ‖(r.slot i).B ω ((r.slot i).z (r.D.w (ω k).1))‖ ^ 2
  have he (h : H) (k : Fin n) :
      ‖r.inputs i h ω k‖ ^ 2 = z k * r.D.score h (ω k).1 ^ 2 := by
    rw [inputs, observed, obs, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  change Restricted.empirical (fun k => ‖r.inputs i r.hₙ ω k‖ ^ 2 -
    ‖r.inputs i y ω k‖ ^ 2) / w ≤ _
  simp_rw [he, ← mul_sub]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_)
    (mul_pos (weight_pos r.D) (g.law n i).spos).le
  refine (Restricted.split_diagonal hn (fun k => r.leverage i (ω k).1) z _ _
    (fun k => a.leverage_error ω hg (ω k).1)
    (fun k => r.D.score_bound r.hₙ (ω k).1) (fun k => r.D.score_bound y (ω k).1)).trans ?_
  exact add_le_add_left (weighted_center r i ω y) _

end Row.Valid
end AHT.Size
