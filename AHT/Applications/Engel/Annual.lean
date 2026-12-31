import Mathlib.Data.Real.StarOrdered
import AHT.Applications.Engel.Tail
import Mathlib.Analysis.Matrix.PosDef

/-! The trace and Frobenius norm of the annual covariance blocks
in terms of their nonnegative eigenvalues. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Mean
open Real
variable {T A : Type} [Fintype T] [Fintype A] {n : T → ℕ}
    (x : ∀ t, Fin (n t) → A → ℝ)

def omega (t : T) (a b : A) :=
  (∑ i, x t i a * x t i b) / (n t:ℝ)

def traceBlock (t : T) := ∑ a, omega x t a a

def trace := ∑ t, traceBlock x t

def frob := √(∑ t, ∑ a, ∑ b, omega x t a b ^ 2)

open Matrix Unitary

omit [Fintype T] in
theorem block_psd (t : T) : (Matrix.of (omega x t)).PosSemidef := by
  let M : Matrix (Fin (n t)) A ℝ := Matrix.of (x t)
  have he : Matrix.of (omega x t) = (n t:ℝ)⁻¹ • (M.conjTranspose * M) := by
    ext a b
    simp [M,omega,Matrix.mul_apply,div_eq_inv_mul]
  rw [he]
  exact (posSemidef_conjTranspose_mul_self M).smul (by positivity)

omit [Fintype T] in
theorem block_spectrum (t : T) :
    ∃ e : A → ℝ, (∀ i, 0 ≤ e i) ∧ traceBlock x t = ∑ i, e i ∧
      (∑ i, ∑ j, omega x t i j ^ 2) = ∑ i, e i ^ 2 := by
  classical
  let M := Matrix.of (omega x t)
  have h : M.PosSemidef := block_psd x t
  refine ⟨h.1.eigenvalues,h.eigenvalues_nonneg,?_,?_⟩
  · change M.trace = _
    simpa using h.1.trace_eq_sum_eigenvalues
  have he : (∑ i, ∑ j, omega x t i j ^ 2) = (M*M).trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply,mul_apply]
    exact Finset.sum_congr rfl fun j _ => by
      change omega x t i j ^ 2 = omega x t i j * omega x t j i
      rw [sq,show omega x t j i = omega x t i j by simp [omega,mul_comm]]
  rw [he]
  conv_lhs =>
    rw [h.1.spectral_theorem,← map_mul,diagonal_mul_diagonal,conjStarAlgAut_apply,
      trace_mul_cycle,coe_star_mul_self,one_mul,trace_diagonal]
  simp [sq]

theorem spectrum :
    ∃ e : T × A → ℝ, (∀ i, 0 ≤ e i) ∧ trace x = ∑ i, e i ∧
      frob x = √(∑ i, e i ^ 2) := by
  choose e hp ht hf using block_spectrum x
  refine ⟨fun i => e i.1 i.2,fun i => hp i.1 i.2,?_,?_⟩
  · rw [trace,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => ht i
  · rw [frob,Fintype.sum_prod_type]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => hf i)

theorem frob_le : frob x ≤ trace x := by
  obtain ⟨e,hp,ht,hf⟩ := spectrum x
  rw [ht,hf,Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ => hp i,?_⟩
  rw [sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := e) (fun j _ => hp j) hi) (hp i)

theorem trace_le :
    trace x ≤ √((Fintype.card T:ℝ)*Fintype.card A) * frob x := by
  obtain ⟨e,_,ht,hf⟩ := spectrum x
  rw [ht,hf]
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod,Nat.cast_mul] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : T × A => (1:ℝ)) e

end AHT.Applications.Engel.Mean
