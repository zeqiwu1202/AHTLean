import AHT.External.Empirical
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic

/-! Scalar and one-sided terms in the bracketing maximal inequality. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace AHT.Empirical
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : I → Ω → ℝ} {n : ℕ}

/-- Uniform bound for each representative and its oscillation.
Independence bounds the variance of the sum. Jensen's inequality
for the absolute centered sum follows from nonnegative variance. -/
theorem scalar_process (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hm : Measurable g) (hb : ∀ z, |g z| ≤ 2) (hn : 0 < n) :
    (∫ x, |process μ g x| ∂iid μ n) ≤ 2 := by
  let X (i : Fin n) (x : Fin n → Ω) := g (x i)
  let T := ∑ i, X i
  have hx (i) : Measurable (X i) := hm.comp (measurable_pi_apply i)
  have hi : iIndepFun X (iid μ n) :=
    iIndepFun_pi (μ := fun _ => μ) (X := fun _ => g) (fun _ => hm.aemeasurable)
  have h2 (i) : MemLp (X i) 2 (iid μ n) :=
    MemLp.of_bound (hx i).aestronglyMeasurable 2
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb (x i))
  have hT : MemLp T 2 (iid μ n) := by
    rw [show T = fun x => ∑ i, X i x by funext x; simp [T,Finset.sum_apply]]
    exact memLp_finsetSum (f := X) Finset.univ fun i _ => h2 i
  have hv : variance T (iid μ n) ≤ (n:ℝ)*4 := by
    rw [show T = ∑ i, X i from rfl,
      IndepFun.variance_sum (fun i _ => h2 i) (fun _ _ _ _ h => hi.indepFun h)]
    calc
      _ ≤ ∑ _ : Fin n, (((2:ℝ)-(-2))/2)^2 :=
        Finset.sum_le_sum fun i _ => variance_le_sq_of_bounded
          (.of_forall fun x => abs_le.mp (hb (x i))) (hx i).aemeasurable
      _ = _ := by norm_num
  have hiX (i) : (∫ x, X i x ∂iid μ n) = ∫ z, g z ∂μ := by
    have hp := measurePreserving_eval (fun _ : Fin n => μ) i
    exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [iid,hp.map_eq])
  let m := ∫ x, T x ∂iid μ n
  have hm' : m = ∑ _ : Fin n, ∫ z, g z ∂μ := by
    simp only [m,T,Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (h2 i).integrable (by norm_num)]
    simp_rw [hiX]
  let Y (x) := |T x - m|
  have hY : MemLp Y 2 (iid μ n) := by
    simpa only [Y,Pi.sub_apply,Real.norm_eq_abs] using (hT.sub (memLp_const m)).norm
  have hj := variance_nonneg Y (iid μ n)
  rw [variance_eq_sub hY] at hj
  rw [variance_eq_integral hT.aemeasurable] at hv
  have hs : (∫ x, Y x ∂iid μ n)^2 ≤ (n:ℝ)*4 := by
    apply le_trans (sub_nonneg.mp hj)
    simpa only [Pi.pow_apply,Y,sq_abs,m] using hv
  have he (x : Fin n → Ω) : |process μ g x| = Y x / √(n:ℝ) := by
    rw [process,abs_div,abs_of_nonneg (sqrt_nonneg _),Finset.sum_sub_distrib]
    simp only [Y,T,hm',Finset.sum_apply,X]
  simp_rw [he]
  rw [integral_div,div_le_iff₀ (by positivity)]
  nlinarith [sq_sqrt (Nat.cast_nonneg n),sqrt_nonneg (n:ℝ)]

variable [Countable I] [Nonempty I]

omit [MeasurableSpace Ω] [Countable I] [Nonempty I] in
theorem class_diameter (hb : ∀ i z, |f i z| ≤ 1) (i j : I) (z : Ω) :
    |f i z - f j z| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [hb i z,hb j z])

theorem positive_control (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i z, |f i z| ≤ 1)
    {e : I → ℝ} {b : ℝ} (hb₀ : 0 ≤ b) (he : ∀ i, |e i| ≤ b) (n : ℕ) :
    Integrable (positivePart μ f e) (iid μ n) ∧
    (∀ x : Fin n → Ω, 0 ≤ positivePart μ f e x) ∧
    ∀ (x : Fin n → Ω) i, process μ (f i) x ≤ positivePart μ f e x + b := by
  have hl (x : Fin n → Ω) : 0 ≤ positivePart μ f e x :=
    Real.iSup_nonneg fun _ => le_max_right _ _
  let B := (n:ℝ)*2/√(n:ℝ) + b
  have hB (x : Fin n → Ω) (i : I) : max (process μ (f i) x - e i) 0 ≤ B := by
    refine max_le ?_ (by unfold B; positivity)
    have hi : |∫ z, f i z ∂μ| ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f i) (C := 1)
        (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb i z)
    have hs : process μ (f i) x ≤ (n:ℝ)*2/√(n:ℝ) := by
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (2:ℝ))
        (fun k _ => by linarith [(abs_le.mp (hb i (x k))).2,(abs_le.mp hi).1])).trans_eq
          (by simp)
    unfold B
    linarith [(abs_le.mp (he i)).1]
  refine ⟨?_,hl,?_⟩
  · have hme : Measurable (positivePart (n := n) μ f e) := by
      apply Measurable.iSup
      intro i
      unfold process
      fun_prop
    refine Integrable.mono' (integrable_const B) hme.aestronglyMeasurable ?_
    exact .of_forall fun x => by rw [norm_of_nonneg (hl x)]; exact ciSup_le (hB x)
  · intro x i
    have hs : max (process μ (f i) x - e i) 0 ≤ positivePart μ f e x :=
      le_ciSup (f := fun i => max (process μ (f i) x - e i) 0)
        (show BddAbove _ from ⟨B,by rintro _ ⟨j,rfl⟩; exact hB x j⟩) i
    linarith [(le_max_left _ _).trans hs,(abs_le.mp (he i)).2]

end AHT.Empirical
