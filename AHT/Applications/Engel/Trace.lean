import AHT.Applications.Engel.Annual

/-! Entries of the Kronecker products and the weighted residual sum of
squares. The dimension 160J used here is distinct from the tail parameter. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Mean
open Real
variable {T A G : Type} [Fintype T] [Fintype A] [Fintype G] {n : T → ℕ}
abbrev Vector (A : Type) [Fintype A] := EuclideanSpace ℝ A
variable (z : ∀ t, Fin (n t) → Vector A) (r : ∀ t, Fin (n t) → Vector G)

def stacked (t : T) (i : Fin (n t)) (a : A × G) := z t i a.1 * r t i a.2

omit [Fintype T] in
theorem kronecker (t : T) (a b : A × G) :
    omega (stacked z r) t a b =
      (∑ i, (z t i a.1 * z t i b.1) * (r t i a.2 * r t i b.2)) / (n t:ℝ) := by
  unfold omega stacked
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

def weight (t : T) (i : Fin (n t)) := ‖z t i‖^2 / (n t:ℝ)

def diagonal := ∑ t, ∑ i, weight z t i * ‖r t i‖^2

def normalization := frob (stacked z r)

def objective :=
  ∑ t, (∑ a : A × G, (∑ i, stacked z r t i a)^2) / (n t:ℝ)

theorem objective_nonneg : 0 ≤ objective z r := by
  unfold objective
  positivity

theorem trace_eq : trace (stacked z r) = diagonal z r := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [traceBlock]
  simp only [omega,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight,div_mul_eq_mul_div,← Finset.sum_div,Fintype.sum_prod_type]
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by unfold stacked; ring

theorem normalization_bounds :
    diagonal z r ≤ √((Fintype.card T:ℝ) * (Fintype.card A * (Fintype.card G:ℝ))) *
      normalization z r ∧ normalization z r ≤ diagonal z r := by
  rw [← trace_eq]
  exact ⟨by simpa only [Fintype.card_prod,Nat.cast_mul] using trace_le (stacked z r),
    frob_le _⟩

theorem annual_bounds {J : ℕ} {n : Fin 20 → ℕ}
    (z : ∀ t, Fin (n t) → Vector (Fin J)) (r : ∀ t, Fin (n t) → Vector (Fin 8)) :
    diagonal z r ≤ √(160*(J:ℝ))*normalization z r ∧ normalization z r ≤ diagonal z r := by
  have h := normalization_bounds z r
  norm_num [show 20*((J:ℝ)*8) = 160*J by ring] at h ⊢
  exact h

end AHT.Applications.Engel.Mean
