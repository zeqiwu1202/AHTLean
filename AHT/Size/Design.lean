import AHT.Core.Quantile
import AHT.Size.Auxiliary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Conditional Bernoulli probabilities from the NPQIV design -/

open Filter Set MeasureTheory ProbabilityTheory
noncomputable section
namespace AHT.Size.Coupling

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  (D : Design H X W Z) (P : Measure Z) [IsProbabilityMeasure P]

def hit (h : H) (z : Z) : Bool := if D.Y z ≤ D.eval h (D.x z) then true else false

def ind (h : H) := (D.below h).indicator (fun _ => (1 : ℝ))

theorem hit_meas (h : H) : Measurable (hit D h) :=
  Measurable.ite (D.below_meas h) measurable_const measurable_const

theorem hit_range (h : H) (z : Z) : ind D h z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ D.below h <;> simp [ind, hz]

theorem hit_int (h : H) : Integrable (ind D h) P :=
  (integrable_const _).indicator (D.below_meas h)

theorem cond_moment (h : H) : ⇑(D.moment P h) =ᵐ[P] fun z => P[ind D h | D.info] z - D.τ := by
  have he := condExp_sub (hit_int D P h) (integrable_const D.τ) D.info
  rw [condExp_const D.info_le] at he
  exact (D.moment_ae P h).trans he

theorem version (h : H) :
    ∃ p : W → ℝ, Measurable p ∧ (∀ w, p w ∈ Icc (0 : ℝ) 1) ∧
      P[ind D h | D.info] =ᵐ[P] p ∘ D.w := by
  have hm : Measurable[D.info] P[ind D h | D.info] := stronglyMeasurable_condExp.measurable
  obtain ⟨g, hg, he⟩ := hm.exists_eq_measurable_comp (f := D.w)
  refine ⟨fun w => max 0 (min 1 (g w)), by fun_prop, ?_, ?_⟩
  · intro w
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hl := condExp_nonneg (m := D.info) (μ := P)
    (f := ind D h) (.of_forall fun z => (hit_range D h z).1)
  have hu := condExp_mono (m := D.info) (hit_int D P h) (integrable_const (1 : ℝ))
    (.of_forall fun z => (hit_range D h z).2)
  rw [condExp_const D.info_le] at hu
  rw [he] at hl hu ⊢
  filter_upwards [hl, hu] with z hz hz'
  change 0 ≤ g (D.w z) at hz
  change g (D.w z) ≤ 1 at hz'
  exact (show max 0 (min 1 (g (D.w z))) = g (D.w z) by
    rw [min_eq_right hz', max_eq_right hz]).symm

theorem conditional_of_version (h : H) {p : W → ℝ} (hp : Measurable p)
    (hr : ∀ w, p w ∈ Icc (0 : ℝ) 1) (he : P[ind D h | D.info] =ᵐ[P] p ∘ D.w) :
    Conditional P D.w (hit D h) p := by
  refine ⟨D.w_meas, hit_meas D h, hp, hr, ?_⟩
  intro f hf hb
  let g (z : Z) := f (D.w z, true) - f (D.w z, false)
  let k (z : Z) := f (D.w z, false)
  have hw : Measurable[D.info] D.w := Measurable.of_comap_le le_rfl
  have hg : Measurable[D.info] g := (hf.comp (hw.prodMk measurable_const)).sub
    (hf.comp (hw.prodMk measurable_const))
  have hg' := hg.mono D.info_le le_rfl
  have hk : Integrable k P := by
    refine (integrable_const (1 : ℝ)).mono'
      (hf.comp (D.w_meas.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  have hgb : ∀ᵐ z ∂P, ‖g z‖ ≤ 1 := .of_forall fun z => by
    obtain ⟨ha, hb'⟩ := hb (D.w z, true)
    obtain ⟨hc, hd⟩ := hb (D.w z, false)
    rw [Real.norm_eq_abs]
    unfold g
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgi : Integrable (g * ind D h) P :=
    (hit_int D P h).bdd_mul hg'.aestronglyMeasurable hgb
  have hgc : Integrable (g * P[ind D h | D.info]) P :=
    integrable_condExp.bdd_mul hg'.aestronglyMeasurable hgb
  have hh : (∫ z, (g * ind D h) z ∂P) = ∫ z, (g * P[ind D h | D.info]) z ∂P := by
    rw [← integral_condExp (f := g * ind D h) D.info_le]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg.stronglyMeasurable
      hgi (hit_int D P h))
  have hh' (z : Z) : f (D.w z, hit D h z) = (g * ind D h) z + k z := by
    by_cases hz : D.Y z ≤ D.eval h (D.x z) <;> simp [g, k, ind, Design.below, hit, hz]
  simp_rw [hh']
  rw [integral_add hgi hk, hh, ← integral_add hgc hk]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  simp only [Pi.mul_apply, hz, Function.comp_apply, mix, g, k]
  ring

theorem conditional_null (h : H) (hz : D.moment P h = 0) :
    Conditional P D.w (hit D h) (fun _ => D.τ) := by
  apply conditional_of_version _ _ _ measurable_const
    (fun _ => ⟨D.level.1.le, D.level.2.le⟩)
  have hv := cond_moment D P h
  rw [hz] at hv
  filter_upwards [hv, Lp.coeFn_zero ℝ 2 P] with z hh he
  exact sub_eq_zero.mp (hh.symm.trans he)


theorem mismatch_bound (h : H) {p : W → ℝ} (he : P[ind D h | D.info] =ᵐ[P] p ∘ D.w) :
    (∫ z, |p (D.w z) - D.τ| ∂P) ≤ ‖D.moment P h‖ := by
  have hi : (∫ z, |p (D.w z) - D.τ| ∂P) = ∫ z, ‖D.moment P h z‖ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [he, cond_moment D P h] with z hz hm
    simp only [Real.norm_eq_abs, hm, hz, Function.comp_apply]
  have ha := Lp.aestronglyMeasurable (D.moment P h)
  rw [hi, integral_norm_eq_lintegral_enorm ha, ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp (D.moment P h)).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) ha)

/-- This is the joint sample coupling and its discrepancy bound for the
actual NPQIV design. Only the true null function has a zero moment. -/
theorem extend_design (h hₙ : H) (hz : D.moment P h = 0) :
    ∃ p : W → ℝ, Conditional P D.w (hit D hₙ) p ∧
      (∫ z, (if hit D hₙ z.1 = star D.w (hit D hₙ) p D.τ z then (0:ℝ) else 1)
        ∂P.prod uniform) ≤ ‖D.moment P hₙ‖ ∧
      ∀ n : ℕ, IdentDistrib
        (fun z : Fin n → Z × ℝ => fun i => (D.w (z i).1, star D.w (hit D hₙ) p D.τ (z i)))
        (fun z : Fin n → Z × ℝ => fun i => (D.w (z i).1, hit D h (z i).1))
        (extension P n) (extension P n) := by
  obtain ⟨p, hp, hr, he⟩ := version D P hₙ
  have hh := conditional_of_version D P hₙ hp hr he
  have ht : D.τ ∈ Icc (0 : ℝ) 1 := ⟨D.level.1.le,D.level.2.le⟩
  exact ⟨p, hh, (hh.expected_mismatch ht).trans_le (mismatch_bound D P hₙ he),
    hh.sample_law ht (conditional_null D P h hz)⟩

end AHT.Size.Coupling
