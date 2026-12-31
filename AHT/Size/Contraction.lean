import AHT.Size.Shapes

/-!
# Removing a degree-two vertex by isotropy

The reduced product may contain loops, whose values are squared norms.
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Graph

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → V} {G J : ℝ}

def terms (l : List (Edge (Fin n))) (x : Fin n → V) := (l.map (dot x)).prod

theorem measurable_terms (l : List (Edge (Fin n))) : Measurable (terms (V := V) l) := by
  induction l with
  | nil => exact (measurable_const (a := (1 : ℝ)) :
        Measurable (fun _ : Fin n → V => (1:ℝ)))
  | cons e l ih => simpa only [terms, List.map_cons, List.prod_cons] using (measurable_dot e).mul ih

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem terms_stable (l : List (Edge (Fin n))) {v : Fin n}
    (h : ∀ e ∈ l, e.1 ≠ v ∧ e.2 ≠ v) (x : Fin n → V) (y : V) :
    terms l (Function.update x v y) = terms l x := by
  unfold terms
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [dot, Function.update_of_ne (h e he).1, Function.update_of_ne (h e he).2]

namespace Sample

omit [BorelSpace V] [SecondCountableTopology V] [IsProbabilityMeasure P] in
theorem dot_bound (h : Sample P X G J) (e : Edge (Fin n)) (ω : Ω) :
    |dot (sample X ω) e| ≤ G ^ 2 := by
  rw [sq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h.bound _ _) (h.bound _ _) (norm_nonneg _) ((norm_nonneg _).trans (h.bound e.1 ω)))

omit [BorelSpace V] [SecondCountableTopology V] [IsProbabilityMeasure P] in
theorem terms_bound (h : Sample P X G J) (l : List (Edge (Fin n))) (ω : Ω) :
    |terms l (sample X ω)| ≤ (G ^ 2) ^ l.length := by
  induction l with
  | nil => simp [terms]
  | cons e l ih =>
    rw [List.length_cons, pow_succ']
    simp only [terms, List.map_cons, List.prod_cons, abs_mul] at *
    exact mul_le_mul (h.dot_bound e ω) ih (abs_nonneg _) (sq_nonneg _)

theorem integrable_terms (h : Sample P X G J) (l : List (Edge (Fin n))) :
    Integrable (terms l ∘ sample X) P := by
  have hm : Measurable (sample X) := measurable_pi_lambda _ h.meas
  exact (integrable_const ((G ^ 2)^l.length)).mono'
    ((measurable_terms l).comp hm).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.terms_bound l ω)

/-- Integrate the vertex v out of the two incident edges. -/
theorem contract (h : Sample P X G J) {a b v : Fin n} (ha : a ≠ v) (hb : b ≠ v)
    (l : List (Edge (Fin n))) (hl : ∀ e ∈ l, e.1 ≠ v ∧ e.2 ≠ v) :
    (∫ ω, ⟪X a ω, X v ω⟫ * (⟪X b ω, X v ω⟫ * terms l (sample X ω)) ∂P) =
      ∫ ω, ⟪X a ω, X b ω⟫ * terms l (sample X ω) ∂P := by
  let r := (a,v) :: (b,v) :: l
  have he (ω u : Ω) :
      terms r (Function.update (sample X ω) v (X v u)) =
        (⟪X a ω,X v u⟫ * ⟪X b ω,X v u⟫) * terms l (sample X ω) := by
    have ht := terms_stable l hl (sample X ω) (X v u)
    unfold terms at ht
    simp only [r, terms, List.map_cons, List.prod_cons, ht, dot,
      Function.update_of_ne ha, Function.update_of_ne hb, Function.update_self, mul_assoc]
    rfl
  change (∫ ω, terms r (sample X ω) ∂P) = _
  rw [resample h.meas h.indep v _ (measurable_terms r) (h.integrable_terms r)]
  simp_rw [he, integral_mul_const, h.isotropic]

theorem pair (h : Sample P X G J) {a b : Fin n} (hab : a ≠ b) :
    (∫ ω, ⟪X a ω, X b ω⟫ ^ 2 ∂P) = J := by
  have he := h.contract hab hab [] (by simp)
  simpa only [terms, List.map_nil, List.prod_nil, mul_one, ← sq,
    real_inner_self_eq_norm_sq, h.norm_sq] using he

theorem loop (h : Sample P X G J) {a b : Fin n} (hab : a ≠ b) :
    (∫ ω, ⟪X a ω, X a ω⟫ * ⟪X b ω, X b ω⟫ ∂P) = J^2 := by
  let l := [(a,a), (b,b)]
  change (∫ ω, ⟪X a ω, X a ω⟫ * ⟪X b ω, X b ω⟫ ∂P) = _
  have he := resample h.meas h.indep b _ (measurable_terms l) (h.integrable_terms l)
  simp only [l, terms, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
    dot, Function.update_of_ne hab, Function.update_self, sample, real_inner_self_eq_norm_sq] at he
  simp_rw [integral_const_mul, h.norm_sq, integral_mul_const, h.norm_sq] at he
  simpa only [real_inner_self_eq_norm_sq, sq J] using he

end Sample
end AHT.Size.Graph
