import AHT.Size.Resampling
import AHT.Size.Coupling
import AHT.Size.Covariance

/-! # The raw product moments in the Bernoulli comparison of Lemma B.11 -/

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.PairKernel

abbrev Obs (V : Type*) := V × ℝ × ℝ

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → Obs V}
  {G δ : ℝ} {m : V}

def K (x y : Obs V) := (x.2.1 * y.2.1 - x.2.2 * y.2.2) * ⟪x.1, y.1⟫

def R (m : V) (x : Obs V) := x.2.1 * ⟪x.1,m⟫

def gap (x : Obs V) := (x.2.1 - x.2.2)^2

def term (x y : Obs V) := gap x * ⟪x.1, y.1⟫ ^ 2

def raw (X : Fin n → Ω → Obs V) (i k : Fin n) (ω : Ω) :=
  if i = k then 0 else K (X i ω) (X k ω)

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem symm (x y : Obs V) : K x y = K y x := by
  rw [K, K, real_inner_comm]
  ring

/-- The one-observation assumptions involve only the projected instrument
z, the original residual a and the auxiliary residual b. -/
structure Model (P : Measure Ω) (X : Fin n → Ω → Obs V) (m : V) (G δ : ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  z : ∀ i ω, ‖(X i ω).1‖ ≤ G
  a : ∀ i ω, |(X i ω).2.1| ≤ 1
  b : ∀ i ω, |(X i ω).2.2| ≤ 1
  iso : ∀ i u, (∫ ω, ⟪u,(X i ω).1⟫ ^ 2 ∂P) = ‖u‖ ^ 2
  mean : ∀ i u, (∫ ω, (X i ω).2.1 * ⟪u,(X i ω).1⟫ ∂P) = ⟪u,m⟫
  aux : ∀ i u, (∫ ω, (X i ω).2.2 * ⟪u,(X i ω).1⟫ ∂P) = 0
  mismatch : ∀ i, (∫ ω, gap (X i ω) ∂P) ≤ δ

def edge (i j : Fin n) (x : Fin n → Obs V) := K (x i) (x j)

def single (m : V) (i : Fin n) (x : Fin n → Obs V) := R m (x i)

theorem meas_K : Measurable (fun z : Obs V × Obs V => K z.1 z.2) := by
  have h1 : Measurable (fun z : Obs V × Obs V => z.1.1) := by fun_prop
  have h2 : Measurable (fun z : Obs V × Obs V => z.2.1) := by fun_prop
  unfold K
  exact Measurable.mul (by fun_prop)
    (h1.stronglyMeasurable.inner (𝕜 := ℝ) h2.stronglyMeasurable).measurable

theorem meas_R : Measurable (R m) := by
  exact Measurable.mul (by fun_prop)
    (measurable_fst.stronglyMeasurable.inner (𝕜 := ℝ) stronglyMeasurable_const).measurable

theorem meas_edge (i j : Fin n) : Measurable (edge (V := V) i j) :=
  (meas_K (V := V)).comp (show Measurable (fun x : Fin n → Obs V => (x i, x j)) by fun_prop)

theorem meas_single (i : Fin n) : Measurable (single m i) :=
  meas_R.comp (measurable_pi_apply i)

namespace Model

omit [BorelSpace V] [SecondCountableTopology V] [IsProbabilityMeasure P] in
theorem inner_bound (h : Model P X m G δ) (i j : Fin n) (ω : Ω) :
    |⟪(X i ω).1,(X j ω).1⟫| ≤ G^2 := by
  rw [sq]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.z i ω) (h.z j ω) (norm_nonneg _)
    ((norm_nonneg _).trans (h.z j ω)))

omit [BorelSpace V] [SecondCountableTopology V] [IsProbabilityMeasure P] in
theorem K_bound (h : Model P X m G δ) (i j : Fin n) (ω : Ω) :
    |K (X i ω) (X j ω)| ≤ 2 * G^2 := by
  rw [K, abs_mul]
  have hf {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx
  exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hf (h.a i ω) (h.a j ω))
    (hf (h.b i ω) (h.b j ω))).trans (by norm_num))) (h.inner_bound i j ω) (abs_nonneg _)
    (by norm_num)

omit [BorelSpace V] [SecondCountableTopology V] [IsProbabilityMeasure P] in
theorem R_bound (h : Model P X m G δ) (i : Fin n) (ω : Ω) :
    |R m (X i ω)| ≤ G * ‖m‖ := by
  rw [R, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.a i ω)).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.z i ω) (norm_nonneg _)))

theorem integrable_pair (h : Model P X m G δ) (i j : Fin n) :
    Integrable (fun ω => K (X i ω) (X j ω)) P :=
  (integrable_const (2 * G^2)).mono'
    (meas_K.comp ((h.meas i).prodMk (h.meas j))).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.K_bound i j ω)

theorem integrable_single (h : Model P X m G δ) (i : Fin n) :
    Integrable (fun ω => R m (X i ω)) P :=
  (integrable_const (G * ‖m‖)).mono' (meas_R.comp (h.meas i)).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.R_bound i ω)

theorem cond_K (h : Model P X m G δ) (i : Fin n) (x : Obs V) :
    (∫ ω, K x (X i ω) ∂P) = R m x := by
  have hi (f : Obs V → ℝ) (hf : Measurable f) (hb : ∀ ω, |f (X i ω)| ≤ 1) :
      Integrable (fun ω => f (X i ω) * ⟪x.1, (X i ω).1⟫) P := by
    have hm := (stronglyMeasurable_const (b := x.1)).inner (𝕜 := ℝ)
      (h.meas i).fst.stronglyMeasurable
    refine (integrable_const (‖x.1‖ * G)).mono' (((hf.comp (h.meas i)).stronglyMeasurable.mul
      hm).aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb ω)).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.z i ω) (norm_nonneg _)))
  have h1 := hi (fun y => y.2.1) (by fun_prop) (h.a i)
  have h2 := hi (fun y => y.2.2) (by fun_prop) (h.b i)
  simp only [K, sub_mul, mul_assoc]
  rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    h.mean, h.aux, mul_zero, sub_zero]
  rfl

end Model
end AHT.Size.PairKernel
