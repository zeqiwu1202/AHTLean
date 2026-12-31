import AHT.Consequences.Link
import Mathlib.Analysis.Asymptotics.Defs

/-! # The exact link and a uniform approximation error of smaller order -/

namespace AHT.Consequences
noncomputable section

open Spectral Submodule Filter Asymptotics
open scoped RealInnerProductSpace

variable {E F H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def ExactLink (e : HilbertBasis ℕ ℝ H) (ν : ℕ → ℝ)
    (T : H →L[ℝ] G) (c C : ℝ) :=
  ∀ x, c^2 * weighted e ν x ≤ ‖T x‖^2 ∧ ‖T x‖^2 ≤ C^2 * weighted e ν x

variable [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ F] [CompleteSpace G]

def compression (U : E →ₗᵢ[ℝ] H) (B : F →ₗᵢ[ℝ] G) (T : H →L[ℝ] G) :=
  (analysisMap B).comp (T.comp (synth U))

variable {e : HilbertBasis ℕ ℝ H} {ν : ℕ → ℝ} {T : H →L[ℝ] G} {c C : ℝ}

theorem ExactLink.finite (h : ExactLink e ν T c C)
    (hC : 0 ≤ C) (hn : AntitoneOn ν (Set.Ici 1)) {J : ℕ} (hJ : 0 < J) (hp : 0 < ν J)
    (U : E →ₗᵢ[ℝ] H) (B : F →ₗᵢ[ℝ] G)
    (hU : Set.range U = (initial e J : Set H)) {ε : ℝ}
    (hB : ∀ x ∈ initial e J, ‖x‖ = 1 → bestError B (T x) ≤ ε) :
    c * ν J - ε ≤ minStretch (compression U B T) ∧
      minStretch (compression U B T) ≤ C * ν J := by
  constructor
  · obtain ⟨z,hz,he⟩ := minStretch_attained (compression U B T)
    have hu : U z ∈ initial e J := hU.le (Set.mem_range_self z)
    have hu' : ‖U z‖ = 1 := (U.norm_map z).trans hz
    have hl := weighted_lower e ν hu hp hn
    rw [hu',one_pow,mul_one] at hl
    have ht : c * ν J ≤ ‖T (U z)‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hl (sq_nonneg c)).trans (h _).1
    rw [he]
    exact (sub_le_sub ht (hB _ hu hu')).trans (analysis_bounds B _).1
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    have hj : e j ∈ initial e (j+1) := subset_span ⟨j,Nat.lt_succ_self _,rfl⟩
    obtain ⟨z,hz⟩ := hU.ge hj
    have hu : ‖z‖ = 1 := by rw [← U.norm_map z,hz,e.orthonormal.norm_eq_one]
    refine (minStretch_unit (compression U B T) hu).trans ((analysis_bounds B (T (U z))).2.trans ?_)
    rw [hz]
    apply le_of_sq_le_sq _ (mul_nonneg hC hp.le)
    rw [mul_pow,← weighted_single e]
    exact (h _).2

theorem polynomial_sieve {P : Type*} {k : ℕ → ℕ} {a d c₀ C₀ : ℝ}
    {A D : P → Type*}
    [∀ p, NormedAddCommGroup (A p)] [∀ p, InnerProductSpace ℝ (A p)]
    [∀ p, NormedAddCommGroup (D p)] [∀ p, InnerProductSpace ℝ (D p)]
    [∀ p, CompleteSpace (D p)]
    (hc : 0 < c) (hC : 0 ≤ C)
    (e : ∀ p, HilbertBasis ℕ ℝ (A p)) (T : ∀ p, A p →L[ℝ] D p)
    (U : ∀ J p, EuclideanSpace ℝ (Fin J) →ₗᵢ[ℝ] A p)
    (B : ∀ J p, EuclideanSpace ℝ (Fin (k J)) →ₗᵢ[ℝ] D p)
    (hl : ∀ p, ExactLink (e p) ν (T p) c C)
    (hn : AntitoneOn ν (Set.Ici 1)) (hp : ∀ J > 0, 0 < ν J)
    (hν : ∀ᶠ J : ℕ in atTop, c₀*(J:ℝ)^(-a/d) ≤ ν J ∧ ν J ≤ C₀*(J:ℝ)^(-a/d))
    (hU : ∀ J p, Set.range (U J p) = (initial (e p) J : Set (A p)))
    {ε : ℕ → ℝ} (hε : ε =o[atTop] ν)
    (hB : ∀ᶠ J : ℕ in atTop, ∀ p, ∀ x ∈ initial (e p) J, ‖x‖ = 1 →
      bestError (B J p) (T p x) ≤ ε J) :
    ∀ᶠ J : ℕ in atTop, ∀ p, (c/2*c₀)*(J:ℝ)^(-a/d) ≤
      minStretch (compression (U J p) (B J p) (T p)) ∧
      minStretch (compression (U J p) (B J p) (T p)) ≤ (C*C₀)*(J:ℝ)^(-a/d) := by
  filter_upwards [hν,hB,hε.bound (half_pos hc),eventually_gt_atTop 0] with J hν' hb he hJ p
  haveI : NeZero J := ⟨hJ.ne'⟩
  obtain ⟨h₁,h₂⟩ := (hl p).finite hC hn hJ (hp _ hJ) (U J p) (B J p) (hU J p) (hb p)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hp _ hJ)] at he
  rw [mul_assoc,mul_assoc C]
  refine ⟨(mul_le_mul_of_nonneg_left hν'.1 (half_pos hc).le).trans (le_trans ?_ h₁),
    h₂.trans (mul_le_mul_of_nonneg_left hν'.2 hC)⟩
  linarith [le_abs_self (ε J)]

end
end AHT.Consequences
