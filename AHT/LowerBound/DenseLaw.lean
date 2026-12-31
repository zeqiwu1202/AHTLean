import AHT.LowerBound.DensePair

/-! The paired signs change only the tails of the response density. -/
noncomputable section
open MeasureTheory Finset ProbabilityTheory
namespace AHT.LowerBound
open Dense Bump Response

variable {d K J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {P : Model d J μ} {g h : P.Functions}

theorem Model.reweight {r : Model.Obs d X → ℝ}
    (hr : Measurable r) (hn : ∀ z, 0 ≤ r z)
    (hf : ∀ w x y, P.f h.val x w y = r (w,x,y) * P.f g.val x w y) :
    P.obsLaw h = (P.obsLaw g).withDensity (fun z => ENNReal.ofReal (r z)) := by
  haveI := P.conditional_markov g.property
  haveI := P.conditional_markov h.property
  haveI := P.yKernel_markov g.property
  haveI := P.yKernel_markov h.property
  let q := fun z => ENNReal.ofReal (r z)
  have hq : Measurable q := hr.ennreal_ofReal
  have hy (w : Point d) (x : X) : P.yKernel h.val (w,x) =
      (P.yKernel g.val (w,x)).withDensity (fun y => q (w,x,y)) := by
    have hm : Measurable (fun y => q (w,x,y)) :=
      hq.comp (measurable_prodMk_left.comp measurable_prodMk_left)
    have hv := (P.response_probability g.val x w).1.aemeasurable.ennreal_ofReal
    rw [P.yKernel_apply h.property, P.yKernel_apply g.property,
      ← withDensity_mul₀ hv hm.aemeasurable]
    congr 1
    funext y
    rw [hf, ENNReal.ofReal_mul (hn _), mul_comm]
    rfl
  ext U hU
  unfold Model.obsLaw Model.joint
  rw [Measure.compProd_apply hU, withDensity_apply _ hU,
    ← lintegral_indicator hU q, Measure.lintegral_compProd (hq.indicator hU)]
  apply lintegral_congr
  intro w
  have hw := hU.preimage (measurable_prodMk_left (x := w))
  unfold Model.conditional
  rw [Kernel.compProd_apply hw, Kernel.lintegral_compProd _ _ _ (f := fun b => U.indicator q (w,b))
    ((hq.indicator hU).comp (measurable_prodMk_left (x := w)))]
  apply lintegral_congr
  intro x
  have hx := hw.preimage (measurable_prodMk_left (x := x))
  rw [hy, withDensity_apply _ hx, ← lintegral_indicator hx]
  apply lintegral_congr
  intro y
  by_cases hmem : (w,x,y) ∈ U <;> simp [hmem, q]

namespace BoundaryFamily
variable {F : BoundaryFamily P} {e : Fin K × Bool ≃ Fin J} {θ : Fin K → Bool}
    (hg : F.Trace 0 0 g.val) (hh : F.Trace (paired e θ) 1 h.val)

include hg hh in
theorem dense_likelihood (w : Point d) (x : X) (y : ℝ) :
    P.f h.val x w y = (1 + signal (F.pairScore e g) θ (w,x,y)) * P.f g.val x w y := by
  have he : P.avg h.val w = P.avg g.val w + 1 * F.change e θ w := by
    rw [one_mul]
    exact F.dense_affine e hg hh w
  rw [F.signal_eq]
  simpa only [one_mul] using P.likelihood x w g.property he y

include hg hh in
theorem dense_positive (z : Model.Obs d X) :
    0 ≤ 1 + signal (F.pairScore e g) θ z := by
  obtain ⟨w,x,y⟩ := z
  by_cases hp : 0 < P.f g.val x w y
  · apply nonneg_of_mul_nonneg_left _ hp
    rw [← dense_likelihood hg hh]
    exact (P.response_bounds h.property x w y).1
  have hl : y ∉ left P.B := fun hy =>
    hp ((P.lo_pos x w g.property).trans_eq (P.f_left g.val x w hy).symm)
  have hr : y ∉ right P.B := fun hy =>
    hp ((P.hi_pos x w g.property).trans_eq (P.f_right g.val x w hy).symm)
  rw [F.signal_eq]
  simp [Model.U, hl, hr]

include hg hh in
theorem dense_reweight :
    P.obsLaw h = (P.obsLaw g).withDensity
      (fun z => ENNReal.ofReal (1 + signal (F.pairScore e g) θ z)) := by
  refine Model.reweight ?_ (dense_positive hg hh) (dense_likelihood hg hh)
  apply measurable_const.add
  exact Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.mul ((F.score_measurable g _).sub (F.score_measurable g _))

variable (e) (hθ : (Fin K → Bool) → P.Functions)
    (ht : ∀ θ, F.Trace (paired e θ) 1 (hθ θ).val)

def experiment (hg : F.Trace 0 0 g.val)
    (ht : ∀ θ, F.Trace (paired e θ) 1 (hθ θ).val) : Experiment (P.obsLaw g) K where
  U := F.pairScore e g
  square := F.pair_mem e g
  mean := F.pair_mean e g
  separated := F.pair_disjoint e g
  positive θ := dense_positive hg (ht θ)

include hg ht in
theorem experiment_exponent_tail (n : ℕ) :
    (n:ℝ)^2/2 * ∑ k, (experiment e hθ hg ht).v k^2 ≤
      (tailConstant P)^2 / 4 * ((n:ℝ)^2 * (P.ν * F.δ)^4 / J) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast P.G.count
  have hk : (K:ℝ) * 2 = J := by exact_mod_cast paired_count e
  have hu (k : Fin K) : (experiment e hθ hg ht).v k^2 ≤ (tailConstant P * (P.ν^2 * F.δ^2 / J))^2 :=
    pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (F.pair_second_tail e g k) _
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => hu k))
    (by positivity : (0:ℝ) ≤ (n:ℝ)^2/2))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (K:ℝ) = (J:ℝ)/2 by linarith]
  apply le_of_eq
  field_simp
  ring

include hg ht in
theorem experiment_exponent_bound (n : ℕ) :
    (n:ℝ)^2/2 * ∑ k, (experiment e hθ hg ht).v k^2 ≤
      (tailConstant P)^2 * ((n:ℝ)^2 * (P.ν * F.δ)^4 / J) := by
  refine (experiment_exponent_tail e hg hθ ht n).trans ?_
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (tailConstant P)]) (by positivity)

include hg ht in
theorem experiment_exponent (n : ℕ) :
    (n:ℝ)^2/2 * ∑ k, (experiment e hθ hg ht).v k^2 ≤
      (n:ℝ)^2 * (P.ν * F.δ)^4 / J := by
  refine (experiment_exponent_bound e hg hθ ht n).trans ?_
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (tailConstant_pos P).le (by linarith [tailConstant_le P]))

end BoundaryFamily
end AHT.LowerBound
