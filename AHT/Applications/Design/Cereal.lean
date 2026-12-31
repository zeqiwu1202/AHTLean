import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Empirical cereal demand. The two within-group log shares can be
evaluated directly on the observed pairs, and imply the weaker symmetry
restriction for the same element of the identified set. -/
noncomputable section
open Real
namespace AHT.Applications.Design.Cereal
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]

abbrev Pair := ℝ × ℝ

def pairs (p s : A → ℝ) (a : ℝ) (j : A) : Pair := (p j,log (s j / a))

def amount (v : A → Pair) := ∑ j, exp (v j).2

def withinGroup (v : A → Pair) (w : B → Pair) := log (1/(1 + amount v + amount w))

theorem sum_relative (p s : A → ℝ) {a : ℝ} (ha : 0 < a) (hs : ∀ j, 0 < s j) :
    amount (pairs p s a) = (∑ j, s j) / a := by
  rw [amount,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (exp_log (div_pos (hs i) ha)).trans (div_eq_mul_inv _ _)

theorem within_formula (p s : A → ℝ) (q t : B → ℝ) {a : ℝ} (ha : 0 < a)
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j) :
    withinGroup (pairs p s a) (pairs q t a) = log (a / (a + ∑ j, s j + ∑ j, t j)) := by
  rw [withinGroup,sum_relative p s ha hs,sum_relative q t ha ht]
  congr 1
  rw [← div_self ha.ne',← add_div,← add_div]
  field_simp

theorem unchanged (v : A → Pair) (w : B → Pair) (σ : Equiv.Perm A) (τ : Equiv.Perm B) :
    withinGroup (v ∘ σ) (w ∘ τ) = withinGroup v w := by
  have he {I : Type} [Fintype I] (v : I → Pair) (σ : Equiv.Perm I) :
      amount (v ∘ σ) = amount v := Equiv.sum_comp σ (fun i => exp (v i).2)
  rw [withinGroup,he,he,withinGroup]

abbrev Response (A B D : Type) := ℝ → (A → Pair) → (B → Pair) → (D → Pair) → ℝ

def ipdl (α β γ : ℝ) : Response A B D :=
  fun p v w z => -α*p + β*withinGroup v w + γ*withinGroup v z

def symmetric (g : Response A B D) :=
  ∀ p v w z (σ : Equiv.Perm A) (τ : Equiv.Perm B) (δ : Equiv.Perm D),
    g p (v ∘ σ) (w ∘ τ) (z ∘ δ) = g p v w z

theorem implication (I : Set (Response A B D))
    (h : ∃ α β γ, ipdl α β γ ∈ I) : ∃ g ∈ I, symmetric g := by
  obtain ⟨α,β,γ,hg⟩ := h
  refine ⟨_,hg,?_⟩
  intro p v w z σ τ δ
  simp only [ipdl,unchanged]

theorem strict : ∃ g : Response A B D, symmetric g ∧ ∀ α β γ, g ≠ ipdl α β γ := by
  refine ⟨fun p _ _ _ => p^2,fun _ _ _ _ _ _ _ => rfl,?_⟩
  intro α β γ he
  have h (p : ℝ) := congrFun (congrFun (congrFun (congrFun he p)
    (fun _ => (0,0))) (fun _ => (0,0))) (fun _ => (0,0))
  simp only [ipdl] at h
  linarith [h 0,h 1,h 2]

end AHT.Applications.Design.Cereal
