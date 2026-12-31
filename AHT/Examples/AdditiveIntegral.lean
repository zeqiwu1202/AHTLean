import AHT.Examples.Additive
import AHT.Examples.Separation
import AHT.Size.Resampling

/-! # Integrating the full coordinate difference on a product rectangle -/

open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace AHT.Examples.Additive

variable {n : ℕ} {V : Type*} [MeasurableSpace V] {P : Measure (Fin n → V)}
  [IsProbabilityMeasure P] {φ : (Fin n → V) → ℝ} {ψ : Fin n → V → ℝ}

def tensor (ψ : Fin n → V → ℝ) (x : Fin n → V) := ∏ i, ψ i (x i)

def term (φ : (Fin n → V) → ℝ) (ψ : Fin n → V → ℝ) (z : Fin n → V)
    (s : Finset (Fin n)) (x : Fin n → V) := φ (hybrid x z s) * tensor ψ x

theorem term_meas (hm : Measurable φ) (hp : ∀ i, Measurable (ψ i))
    (z : Fin n → V) (s : Finset (Fin n)) : Measurable (term φ ψ z s) := by
  have hh : Measurable (fun x => hybrid x z s) := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ s
    · simpa only [hybrid, if_pos h] using
        (measurable_pi_apply i : Measurable (fun x : Fin n → V => x i))
    · simp only [hybrid, if_neg h]
      exact measurable_const
  exact (hm.comp hh).mul (Finset.measurable_fun_prod _ fun i _ => (hp i).comp (measurable_pi_apply i))

omit [MeasurableSpace V] in
theorem update_term (φ : (Fin n → V) → ℝ) (ψ : Fin n → V → ℝ) (z x : Fin n → V)
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (y : V) :
    term φ ψ z s (Function.update x i y) =
      (φ (hybrid x z s) * ∏ j ∈ univ.erase i, ψ j (x j)) * ψ i y := by
  have he : hybrid (Function.update x i y) z s = hybrid x z s := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [hybrid, hi]
    · simp [hybrid, Function.update_of_ne hj]
  rw [term,he,tensor,← prod_erase_mul _ _ (mem_univ i), Function.update_self,← mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem missing_integral (hind : iIndepFun (fun i => Function.eval i) P)
    (hm : Measurable φ) (hp : ∀ i, Measurable (ψ i))
    (hc : ∀ i, (∫ x, ψ i (x i) ∂P) = 0)
    {z : Fin n → V} {s : Finset (Fin n)} (hi : Integrable (term φ ψ z s) P)
    (hs : s ≠ univ) : (∫ x, term φ ψ z s x ∂P) = 0 := by
  obtain ⟨i,_,hx⟩ := not_subset.mp (show ¬univ ⊆ s from fun hg =>
    hs (Subset.antisymm (subset_univ _) hg))
  have he := Size.Graph.resample (fun i => measurable_pi_apply i) hind i _
    (term_meas hm hp z s) hi
  change (∫ x, term φ ψ z s x ∂P) =
    ∫ x, ∫ y, term φ ψ z s (Function.update x i (y i)) ∂P ∂P at he
  rw [he]
  simp_rw [fun x y => update_term φ ψ z x hx y, integral_const_mul, hc, mul_zero, integral_zero]

/-- Only φ and the test functions need to be measurable. No measurability
or integrability of a particular additive representation is used. -/
theorem orthogonal [Nonempty (Fin n)] {K : Type*} [Fintype K]
    (hind : iIndepFun (fun i => Function.eval i) P)
    (hm : Measurable φ) (hp : ∀ i, Measurable (ψ i))
    (hc : ∀ i, (∫ x, ψ i (x i) ∂P) = 0)
    (z : Fin n → V) (hi : ∀ s, Integrable (term φ ψ z s) P)
    {a : ℝ} {f : K → (Fin n → V) → ℝ} {t : K → Finset (Fin n)}
    (hf : ∀ k, Depends (f k) (t k)) (hu : ∀ k, t k ≠ univ)
    (hφ : φ = sumBlocks a f) :
    (∫ x, φ x * tensor ψ x ∂P) = 0 := by
  let c := fun s : Finset (Fin n) => (-1 : ℝ)^(n - s.card)
  have he (x : Fin n → V) : (∑ s ∈ univ.powerset, c s * term φ ψ z s x) = 0 := by
    have hd := congrArg (fun a => a * tensor ψ x) (cancellation a hf hu x z)
    simpa only [diff, sum_mul, Function.comp_apply, c, term, card_univ, Fintype.card_fin,
      hφ, mul_assoc, zero_mul] using hd
  have eq := integral_finsetSum (μ := P) (f := fun s x => c s * term φ ψ z s x)
    univ.powerset (fun s _ => (hi s).const_mul _)
  simp_rw [he, integral_zero, integral_const_mul] at eq
  rw [sum_eq_single univ] at eq
  · have hx (x : Fin n → V) : hybrid x z univ = x := by ext; simp [hybrid]
    simpa [c,term,hx] using eq.symm
  · intro s _ hs
    rw [missing_integral hind hm hp hc (hi s) hs,mul_zero]
  · simp

/-- The two cancellation arguments use different information about the blocks. -/
inductive Blocks {n : ℕ} {K : Type*} (t : K → Finset (Fin n)) : Prop
  | additive (h : ∀ k, t k ≠ univ)
  | partialLinear (S : Finset (Fin n)) (hs : S.Nonempty) (hn : S ≠ univ)
      (h : ∀ k, t k ⊆ S ∨ t k ⊆ Sᶜ)

/-- Fix the first block at z. The anchored value vanishes on integration
over that block. The difference depends only on that block and integrates
to zero in the complementary coordinates. -/
theorem anchored {K : Type*} [Fintype K]
    (hind : iIndepFun (fun i => Function.eval i) P) (hm : Measurable φ)
    (hp : ∀ i, Measurable (ψ i)) (hc : ∀ i, (∫ x, ψ i (x i) ∂P) = 0)
    (z : Fin n → V) (hi : ∀ s, Integrable (term φ ψ z s) P)
    {a : ℝ} {f : K → (Fin n → V) → ℝ} {t : K → Finset (Fin n)}
    (hf : ∀ k, Depends (f k) (t k)) (hφ : φ = sumBlocks a f)
    (S : Finset (Fin n)) (hs : S.Nonempty) (hn : S ≠ univ)
    (ht : ∀ k, t k ⊆ S ∨ t k ⊆ Sᶜ) :
    (∫ x, φ x * tensor ψ x ∂P) = 0 := by
  have hd (x : Fin n → V) : φ x - φ (hybrid x z Sᶜ) = φ (hybrid x z S) - φ z := by
    rw [hφ]
    simp only [sumBlocks,add_sub_add_left_eq_sub,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rcases ht k with h|h
    · rw [hf k (hybrid x z Sᶜ) z (fun i hi => by simp [hybrid,h hi]),
        hf k (hybrid x z S) x (fun i hi => by simp [hybrid,h hi])]
    · rw [hf k (hybrid x z Sᶜ) x (fun i hi => by simp [hybrid,h hi]),
        hf k (hybrid x z S) z (fun i hi => by simp [hybrid,mem_compl.mp (h hi)]),
        sub_self,sub_self]
  have hne : Sᶜ ≠ univ := by
    obtain ⟨i,hi⟩ := hs
    exact fun h => mem_compl.mp (show i ∈ Sᶜ by rw [h]; exact mem_univ _) hi
  have h₁ := missing_integral hind hm hp hc (hi Sᶜ) hne
  have h₂ := missing_integral hind hm hp hc (hi S) hn
  have h₀ := missing_integral hind hm hp hc (hi ∅) (by
    obtain ⟨i,_⟩ := hs
    exact fun h => notMem_empty i (h.symm ▸ mem_univ i))
  have he (x) : φ x * tensor ψ x =
      term φ ψ z Sᶜ x + (term φ ψ z S x - term φ ψ z ∅ x) := by
    have hz : hybrid x z ∅ = z := by funext i; simp [hybrid]
    unfold term
    rw [hz,←sub_mul,←hd,sub_mul,add_sub_cancel]
  simp_rw [he]
  rw [integral_add (hi Sᶜ) (show Integrable (fun x => term φ ψ z S x - term φ ψ z ∅ x) P from
    (hi S).sub (hi ∅)),integral_sub (hi S) (hi ∅),h₁,h₂,h₀]
  ring

end AHT.Examples.Additive
