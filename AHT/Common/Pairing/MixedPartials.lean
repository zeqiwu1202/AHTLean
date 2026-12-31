import AHT.Common.Pairing.Cells
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Repeated ordinary partial derivatives in the interior of a rescaled
cell. No regularity across cell boundaries is used. -/
namespace AHT.Common.Pairing.Grid
noncomputable section
open AHT.Common.Support AHT.LowerBound.Bump Function Filter Topology

variable {d n κ : ℕ}

abbrev Multi (d κ : ℕ) := Fin d → Fin (κ+1)

def degree (a : Multi d κ) := ∑ j, (a j).val

def mixedPartial (γ : Multi d κ) (f : Point d → ℝ) : List (Fin d) → Point d → ℝ
  | [], y => f y
  | a :: l, y => iteratedDeriv (γ a).val (fun t => mixedPartial γ f l (update y a t)) (y a)

variable {U : Set (Point d)}

private theorem interior (ho : IsOpen U) {y : Point d} (hy : y ∈ U) (a : Fin d) :
    ∀ᶠ t in 𝓝 (y a), update y a t ∈ U := by
  have h : Continuous (fun t : ℝ => update y a t) :=
    (continuous_update (A := fun _ : Fin d => ℝ) a).comp ((continuous_const (y := y)).prodMk (continuous_id (X := ℝ)))
  exact h.continuousAt.eventually (ho.eventually_mem
    (x := update y a (y a)) (by rwa [update_eq_self]))

theorem mixed_constant (ho : IsOpen U) (γ : Multi d κ) {f : Point d → ℝ} {c : ℝ}
    (h : ∀ y ∈ U, f y = c) (l : List (Fin d))
    (y : Point d) (hy : y ∈ U) :
    mixedPartial γ f l y = if ∀ b ∈ l, γ b = 0 then c else 0 := by
  induction l generalizing y with
  | nil => simp [mixedPartial,h y hy]
  | cons a l ih =>
    have he : (fun t => mixedPartial γ f l (update y a t)) =ᶠ[𝓝 (y a)]
        fun _ => if ∀ b ∈ l, γ b = 0 then c else 0 :=
      (interior ho hy a).mono fun _ ht => ih _ ht
    rw [mixedPartial,he.iteratedDeriv_eq,iteratedDeriv_const]
    by_cases ha : γ a = 0
    · simp [ha]
    simp [ha,show (γ a).val ≠ 0 from fun hh => ha (Fin.ext hh)]

theorem mixed_tensor (ho : IsOpen U) (γ : Multi d κ) {f : Point d → ℝ} (x : Fin n → ℝ)
    (P : Fin n → Fin d → ℝ → ℝ)
    (hp : ∀ j a y, ContDiffAt ℝ (γ a).val (P j a) y)
    (h : ∀ y ∈ U, f y = ∑ j, x j * ∏ a, P j a (y a))
    (l : List (Fin d)) (hl : l.Nodup) (y : Point d) (hy : y ∈ U) :
    mixedPartial γ f l y = ∑ j, x j * ∏ a,
      iteratedDeriv (if a ∈ l then (γ a).val else 0) (P j a) (y a) := by
  induction l generalizing y with
  | nil => simp [mixedPartial,h y hy]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    let Q (j : Fin n) (b : Fin d) :=
      iteratedDeriv (if b ∈ l then (γ b).val else 0) (P j b) (y b)
    let C (j : Fin n) := x j * ∏ b ∈ Finset.univ.erase a, Q j b
    have he : (fun t => mixedPartial γ f l (update y a t)) =ᶠ[𝓝 (y a)]
        fun t => ∑ j, C j * P j a t := by
      filter_upwards [interior ho hy a] with t ht
      rw [ih hl _ ht]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
      simp only [ha,if_false,iteratedDeriv_zero,update_self,C,mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun b hb => by rw [update_of_ne (Finset.mem_erase.mp hb).1]
    rw [mixedPartial,he.iteratedDeriv_eq,iteratedDeriv_fun_sum (f := fun j t => C j * P j a t)
      (fun j _ => contDiffAt_const.mul (hp j a _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul_field,← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    simp only [List.mem_cons,true_or,if_true,C,mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun b hb => by simp only [Q,(Finset.mem_erase.mp hb).1,false_or]

def polynomial (C : Fin (κ+1) → ℝ) (t : ℝ) := ∑ k, C k * t ^ k.val

theorem top_partial (C : Fin (κ+1) → ℝ) (m : Fin (κ+1))
    (h : ∀ k, m < k → C k = 0) (t : ℝ) :
    iteratedDeriv m.val (polynomial C) t = (m.val.factorial:ℝ) * C m := by
  unfold polynomial
  rw [iteratedDeriv_fun_sum (f := fun k t => C k * t ^ k.val) (fun _ _ => by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · simp [Nat.descFactorial_self,mul_comm]
  intro k _ hk
  rcases lt_or_gt_of_ne hk with hl|hl
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Fin.lt_def.mp hl)]
  simp [h k hl]

end
end AHT.Common.Pairing.Grid
