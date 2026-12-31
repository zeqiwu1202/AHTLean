import AHT.Examples.AdditiveAverage
import AHT.Examples.Coding
import AHT.Examples.Fourier

/-! # Reducing additive entropy to fixed lower-dimensional balls -/

open Finset MeasureTheory Real AHT.Power
noncomputable section
namespace AHT.Examples.Additive

variable {I X : Type*} [DecidableEq I] [MeasurableSpace X]
  {P : Measure (I → X)} {H : Set ((I → X) → ℝ)}
  {s : Finset I} {p : ℝ}

/-- One marginal. Y is the projected cube, U and V the frequency spaces
of the kept and integrated variables. The inequality for the squared
norm is the restriction estimate applied to the Plancherel formula. -/
structure Marginal (P : Measure (I → X)) (H : Set ((I → X) → ℝ))
    (s : Finset I) (p : ℝ) where
  U : Type
  V : Type
  Y : Type
  D : Type
  [nU : NormedAddCommGroup U]
  [nV : NormedAddCommGroup V]
  [nD : NormedAddCommGroup D]
  [mU : MeasurableSpace U]
  [mV : MeasurableSpace V]
  [mY : MeasurableSpace Y]
  μ : Measure U
  ν : Measure V
  [sμ : SFinite μ]
  [sν : SFinite ν]
  project : (I → X) → Y
  proj : Measurable project
  value : D → Y → ℝ
  rep : H → D
  repr : ∀ (φ : H) x, average P s φ x = value (rep φ) (project x)
  F : H → U × V → ℂ
  g : V → ℂ
  sq : ∀ φ, MemLp (F φ) 2 (μ.prod ν)
  weight : MemLp g 2 ν
  R : ℝ
  A : ℝ
  radius : 0 ≤ R
  constant : 0 ≤ A
  integrable : ∀ φ, Integrable (Fourier.joint p (F φ)) (μ.prod ν)
  bound : ∀ φ, (∫ z, Fourier.joint p (F φ) z ∂μ.prod ν) ≤ R^2
  restriction : ∀ φ, ‖rep φ‖^2 ≤
    ∫ x, Fourier.energy p (fun x => ∫ y, F φ (x,y) * g y ∂ν) x ∂μ
  fixed : entropy {h | ∃ d : D, ‖d‖ ≤ R * √(∫ y, ‖g y‖^2 ∂ν) ∧ value d = h}
    A (s.card / p)

attribute [instance] Marginal.nU Marginal.nV Marginal.nD Marginal.mU Marginal.mV Marginal.mY
  Marginal.sμ Marginal.sν

theorem marginal_bound (hp : 0 < p) (M : Marginal P H s p) :
    Entropy.Bound (fun φ : H => average P s φ) (s.card / p) := by
  have h (φ : H) : ‖M.rep φ‖ ≤ M.R * √(∫ y, ‖M.g y‖^2 ∂M.ν) := by
    have ht := (M.restriction φ).trans
      (Fourier.average hp.le (M.integrable φ) (M.sq φ) M.weight)
    apply le_of_sq_le_sq _ (mul_nonneg M.radius (sqrt_nonneg _))
    rw [mul_pow,sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact ht.trans (mul_le_mul_of_nonneg_right (M.bound φ)
      (integral_nonneg fun _ => sq_nonneg _))
  refine ⟨M.A,M.constant,fun ε he h1 => ?_⟩
  obtain ⟨c,hc⟩ := M.fixed ε he h1
  let b : Cover (Set.range (fun φ : H => average P s φ)) ε := {
    Index := c.Index
    bracket := fun i => ⟨(c.bracket i).lo ∘ M.project, (c.bracket i).hi ∘ M.project,
      (c.bracket i).lo_meas.comp M.proj,(c.bracket i).hi_meas.comp M.proj⟩
    ordered := fun i x => c.ordered i (M.project x)
    width := fun i x => c.width i (M.project x)
    covers := by
      rintro _ ⟨φ,rfl⟩
      obtain ⟨i,hi⟩ := c.covers _ ⟨M.rep φ,h φ,rfl⟩
      refine ⟨i,fun x => ?_,fun x => ?_⟩
      · exact (hi.1 (M.project x)).trans (M.repr φ x).ge
      · exact (M.repr φ x).le.trans (hi.2 (M.project x)) }
  exact ⟨b,hc⟩

variable [Fintype I] [IsProbabilityMeasure P] [Nonempty H]
  {K : Type*} [Fintype K] {d : ℕ} {t : K → Finset I}

theorem entropy_of_marginals (hp : 0 < p) (hd : ∀ k, (t k).card ≤ d) (hd' : 0 < d)
    (hH : ∀ φ ∈ H, ∃ (a : ℝ) (f : K → (I → X) → ℝ),
      (∀ k, Depends (f k) (t k)) ∧ φ = sumBlocks a f)
    (hm : ∀ φ ∈ H, Measurable φ) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ φ ∈ H, ∀ x, |φ x| ≤ C)
    (m : ∀ s : Finset I, s.Nonempty → s.card ≤ d → Marginal P H s p) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy H A (d / p) := by
  have h0 (φ : H) : |∫ z, φ.val z ∂P| ≤ C := by
    rw [← norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply le_trans _ (show (∫ _ : I → X, C ∂P) ≤ C by simp)
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const C)
      (Filter.Eventually.of_forall fun x => by simpa only [norm_eq_abs] using hb φ φ.property x)
  refine entropy_of_average (P := P) hp hd hH ?_ hd' ?_
    (fun s hs hu => marginal_bound hp (m s hs hu))
  · intro φ hφ x s
    have hh : Measurable (fun z => hybrid x z s) := by
      refine measurable_pi_lambda _ fun i => ?_
      by_cases hi : i ∈ s
      · simp only [hybrid,if_pos hi]
        exact measurable_const
      simpa only [hybrid,if_neg hi] using
        (measurable_pi_apply i : Measurable (fun z : I → X => z i))
    exact Integrable.of_bound ((hm φ hφ).comp hh).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by simpa only [norm_eq_abs] using hb φ hφ (hybrid x z s))
  · have hz (x z : I → X) : hybrid x z ∅ = z := by ext; simp [hybrid]
    have eq : (fun φ : H => average P ∅ φ) = fun φ (_ : I → X) => ∫ z, φ.val z ∂P := by
      funext φ x
      simp only [average,hz]
    rw [eq]
    exact Coding.constant_log hc _ h0

end AHT.Examples.Additive
