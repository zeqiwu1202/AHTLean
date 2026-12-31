import AHT.Common.Support.Operator
import AHT.Common.BRS.Frame
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Order the actual representatives, pull them back onto the supports
and evaluate their finite linear combinations in the two L² spaces. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound.Bump AHT.Common.BRS
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {κ d j : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Dictionary κ d (CubeL2 d)} {M : ℝ}

structure Representatives (D : Dictionary κ d (CubeL2 d)) (M : ℝ) where
  value : Index d → Point d → ℝ
  meas : ∀ i, Measurable (value i)
  agrees : ∀ i, value i =ᵐ[uniformCube d] (D.f i)
  nonneg : 0 ≤ M
  bound : ∀ (n : ℕ) x, x ∈ cube d → ∑ i : Fin n, value (D.order.e i) x ^ 2 ≤ M*n

theorem eval_frame (D : Dictionary κ d (CubeL2 d)) (y : Coords j) :
    ∀ᵐ u ∂uniformCube d, (D.frame j y) u = ∑ i, y i * D.col j i u := by
  suffices h : ∀ I : Finset (Fin j), ∀ᵐ u ∂uniformCube d,
      (∑ i ∈ I, y i • D.col j i) u = ∑ i ∈ I, y i * D.col j i u from h Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 _
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (y i • D.col j i) (∑ l ∈ I, y l • D.col j l),
      Lp.coeFn_smul (y i) (D.col j i)] with u hu he hs
    rw [he,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hu]

namespace Representatives
variable (R : Representatives D M) (S : Iso μ (uniformCube d))

def scalar (i : Index d) := S.pull ((cube d).indicator (R.value i))

def basis (j : ℕ) (x : X) : Coords j :=
  WithLp.toLp 2 (fun i : Fin j => R.scalar S (D.order.e i) x)

theorem measurable [MeasurableEq X] (n : ℕ) : Measurable (R.basis S n) :=
  (WithLp.measurable_toLp _ _).comp (measurable_pi_lambda _ fun i =>
    S.measurable_pull ((R.meas (D.order.e i)).indicator measurableSet_Icc))

theorem nested (j n : ℕ) (h : j ≤ n) (x : X) (i : Fin j) :
    R.basis S n x (Fin.castLE h i) = R.basis S j x i := rfl

theorem envelope (n : ℕ) (x : X) : ‖R.basis S n x‖^2 ≤ M*n := by
  simp only [EuclideanSpace.norm_sq_eq,basis,Real.norm_eq_abs,sq_abs,
    scalar,Iso.pull]
  have hp := mul_nonneg R.nonneg (Nat.cast_nonneg (α := ℝ) n)
  by_cases hx : x ∈ S.good
  · simp only [Set.indicator_of_mem hx,Function.comp_apply]
    by_cases hu : S.toFun x ∈ cube d
    · simp only [Set.indicator_of_mem hu]
      exact R.bound _ _ hu
    simpa [hu] using hp
  simpa [hx] using hp

theorem scalar_ae (i : Index d) : R.scalar S i =ᵐ[μ] (D.f i) ∘ S.toFun := by
  refine (S.pull_ae _).trans (S.forward.quasiMeasurePreserving.ae_eq ?_)
  filter_upwards [R.agrees i,ae_restrict_mem (μ := volume) (s := cube d) measurableSet_Icc]
    with u hu hx
  rw [Set.indicator_of_mem hx,hu]

theorem evaluation (y : Coords j) :
    ∀ᵐ x ∂μ, ⟪R.basis S j x,y⟫ = D.frame j y (S.toFun x) := by
  have h : ∀ᵐ x ∂μ, ∀ i : Fin j, R.basis S j x i = D.col j i (S.toFun x) :=
    ae_all_iff.mpr fun i => R.scalar_ae S (D.order.e i)
  filter_upwards [h,S.forward.quasiMeasurePreserving.ae (eval_frame D y)] with x hx he
  rw [he,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply,hx,mul_comm]

end Representatives
end AHT.Common.Support
