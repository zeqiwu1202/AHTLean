import AHT.Size.Resampling

/-! # Vanishing of any product with a singleton observation in Lemma B.12 -/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Graph

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def dot (x : Fin n → V) (e : Edge (Fin n)) := ⟪x e.1, x e.2⟫

def monomial (q : Quad (Fin n)) (x : Fin n → V) :=
  dot x q.1 * (dot x q.2.1 * (dot x q.2.2.1 * dot x q.2.2.2))

def occurrence (e : Edge (Fin n)) (i : Fin n) :=
  (if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0 : ℕ)

/-- The two low degrees in one coordinate of a product of inner products. -/
structure Low (k : ℕ) (f : V → ℝ) : Prop where
  const : k = 0 → ∃ c, ∀ u, f u = c
  linear : k = 1 → ∃ v, ∀ u, f u = ⟪v, u⟫

theorem Low.mul {k l : ℕ} {f g : V → ℝ} (h : Low k f) (h' : Low l g) :
    Low (k + l) (fun u => f u * g u) := by
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := h.const (by omega)
    obtain ⟨b, hb⟩ := h'.const (by omega)
    exact ⟨a * b, fun u => by rw [ha, hb]⟩
  · intro ho
    by_cases hk : k = 0
    · obtain ⟨a, ha⟩ := h.const hk
      obtain ⟨v, hv⟩ := h'.linear (by omega)
      exact ⟨a • v, fun u => by rw [ha, hv, real_inner_smul_left]⟩
    · obtain ⟨v, hv⟩ := h.linear (by omega)
      obtain ⟨a, ha⟩ := h'.const (by omega)
      exact ⟨a • v, fun u => by rw [ha, hv, real_inner_smul_left, mul_comm]⟩

theorem edge_low (x : Fin n → V) (i : Fin n) (e : Edge (Fin n)) :
    Low (occurrence e i) (fun u => dot (Function.update x i u) e) := by
  by_cases h : e.1 = i <;> by_cases h' : e.2 = i
  · constructor <;> simp [occurrence, h, h']
  · constructor
    · simp [occurrence, h, h']
    · intro _
      exact ⟨x e.2, fun u => by rw [dot, h]; simp [h', real_inner_comm u]⟩
  · constructor
    · simp [occurrence, h, h']
    · intro _
      exact ⟨x e.1, fun u => by rw [dot, h']; simp [h]⟩
  · constructor
    · intro _
      exact ⟨dot x e, fun u => by simp [dot, h, h']⟩
    · simp [occurrence, h, h']

theorem leaf_linear (x : Fin n → V) (q : Quad (Fin n)) {i : Fin n}
    (hi : (vertices q).count i = 1) :
    ∃ v, ∀ u, monomial q (Function.update x i u) = ⟪v,u⟫ := by
  have he := (edge_low x i q.1).mul ((edge_low x i q.2.1).mul
    ((edge_low x i q.2.2.1).mul (edge_low x i q.2.2.2)))
  apply he.linear
  simp only [vertices, List.count_cons, List.count_nil, beq_iff_eq] at hi
  unfold occurrence
  omega

variable [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → V} {G J : ℝ}

/-- Moment conditions of the standardized single-observation vectors. -/
structure Sample (P : Measure Ω) (X : Fin n → Ω → V) (G J : ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  centered : ∀ i, ∫ ω, X i ω ∂P = 0
  bound : ∀ i ω, ‖X i ω‖ ≤ G
  norm_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = J
  isotropic : ∀ i u v, (∫ ω, ⟪u, X i ω⟫ * ⟪v, X i ω⟫ ∂P) = ⟪u,v⟫

theorem measurable_dot (e : Edge (Fin n)) : Measurable (fun x : Fin n → V => dot x e) :=
  ((measurable_pi_apply e.1).stronglyMeasurable.inner (𝕜 := ℝ)
    (measurable_pi_apply e.2).stronglyMeasurable).measurable

theorem measurable_monomial (q : Quad (Fin n)) : Measurable (monomial (V := V) q) :=
  (measurable_dot q.1).mul ((measurable_dot q.2.1).mul
    ((measurable_dot q.2.2.1).mul (measurable_dot q.2.2.2)))

namespace Sample

theorem integral_monomial (h : Sample P X G J) (q : Quad (Fin n)) :
    Integrable (monomial q ∘ sample X) P := by
  have hm : Measurable (sample X) := measurable_pi_lambda _ h.meas
  refine (integrable_const (G^2 * (G^2 * (G^2 * G^2)))).mono'
    ((measurable_monomial q).comp hm).aestronglyMeasurable (Eventually.of_forall ?_)
  intro ω
  have hb (e : Edge (Fin n)) : |dot (sample X ω) e| ≤ G ^ 2 := by
    rw [sq]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (h.bound _ _) (h.bound _ _) (norm_nonneg _) ((norm_nonneg _).trans (h.bound e.1 ω)))
  simp only [Function.comp_apply, monomial, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hb _) (mul_le_mul (hb _) (mul_le_mul (hb _) (hb _) (abs_nonneg _)
    (sq_nonneg _)) (by positivity) (sq_nonneg _)) (by positivity) (sq_nonneg _)

theorem leaf [CompleteSpace V] (h : Sample P X G J) (q : Quad (Fin n)) {i : Fin n}
    (hi : (vertices q).count i = 1) :
    (∫ ω, monomial q (sample X ω) ∂P) = 0 := by
  rw [resample h.meas h.indep i _ (measurable_monomial q) (h.integral_monomial q)]
  have he (ω : Ω) :
      (∫ u, monomial q (Function.update (sample X ω) i (X i u)) ∂P) = 0 := by
    obtain ⟨v, hv⟩ := leaf_linear (sample X ω) q hi
    have hu : Integrable (X i) P :=
      (integrable_const G).mono' (h.meas i).aestronglyMeasurable (.of_forall (h.bound i))
    simp_rw [hv]
    rw [integral_inner hu, h.centered, inner_zero_right]
  simp_rw [he]
  exact integral_zero _ _

end Sample
end AHT.Size.Graph
