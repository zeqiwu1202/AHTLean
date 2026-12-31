import AHT.Common.Pairing.Coefficients

/-! # Construct the descending groups from the actual coefficient table -/

namespace AHT.Common.Pairing
noncomputable section

open Matrix
open scoped RealInnerProductSpace

variable {K E : Type} [Fintype K] [Zero E] {n : ℕ}

/-- Each tensor product has an order, a nonzero common scale at that
order, and a Walsh sign on each cell. The Gram condition is imposed
only on distinct products of the same order. -/
structure LeadingTable (B : K → Matrix {a : E // a ≠ 0} (Fin n) ℝ) where
  ord : Fin n → E
  degree : E → ℕ
  zero : degree 0 = 0
  sign : K → Fin n → ℝ
  sq : ∀ i j, (sign i j)^2 = 1
  orth : ∀ j k, j ≠ k → ord j = ord k → ∑ i, sign i j * sign i k = 0
  scale : E → ℝ
  nz : ∀ a, scale a ≠ 0
  top : ∀ i j (a : {a : E // a ≠ 0}), ord j = a.val →
    B i a j = scale a.val * sign i j
  lower : ∀ i j (a : {a : E // a ≠ 0}), ord j ≠ a.val →
    degree (ord j) ≤ degree a.val → B i a j = 0

namespace LeadingTable
variable {B : K → Matrix {a : E // a ≠ 0} (Fin n) ℝ} (T : LeadingTable B)
    (S : Finset (Fin n)) {a : E} (hs : ∀ j ∈ S, T.ord j = a)

def take : (Fin n → ℝ) →ₗ[ℝ] Vec S.card :=
  (WithLp.linearEquiv 2 ℝ (Fin S.card → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.proj (S.equivFin.symm i).val))

theorem take_zero {x : Fin n → ℝ} (hx : take S x = 0) (j : Fin n) (hj : j ∈ S) : x j = 0 := by
  have h := congrArg (fun v : Vec S.card => v (S.equivFin ⟨j,hj⟩)) hx
  change x (S.equivFin.symm (S.equivFin ⟨j,hj⟩)).val = 0 at h
  rwa [Equiv.symm_apply_apply] at h

def walsh (h : ∀ j ∈ S, T.ord j = a) : Walsh K S.card where
  row i := take S (T.sign i)
  sign i j := T.sq i _
  gram j k := by
    change ∑ i, T.sign i (S.equivFin.symm j).val * T.sign i (S.equivFin.symm k).val = _
    split
    next hj =>
      subst k
      simp [← _root_.sq,T.sq]
    next hj =>
      exact T.orth _ _ (fun he => hj (S.equivFin.symm.injective (Subtype.ext he)))
        ((h _ (S.equivFin.symm j).property).trans (h _ (S.equivFin.symm k).property).symm)

def batch (h : ∀ j ∈ S, T.ord j = a) : Group K (Fin n → ℝ) :=
  ⟨S.card,T.walsh S h,take S⟩

include hs in
theorem eval_batch (i : K) (x : Fin n → ℝ) :
    ⟪(T.batch S hs).W.row i,(T.batch S hs).D x⟫ = ∑ j ∈ S, x j * T.sign i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change ∑ j : Fin S.card, x (S.equivFin.symm j) * T.sign i (S.equivFin.symm j) = _
  rw [Equiv.sum_comp S.equivFin.symm (fun j : ↥S => x j * T.sign i j)]
  exact Finset.sum_coe_sort S (fun j => x j * T.sign i j)

/-- At a nonzero order the derivative kills every locally constant
combination. Once higher groups are gone the derivative recovers the
coefficient row, multiplied by the product of factorials. -/
structure Differential where
  value : K → {a : E // a ≠ 0} → (Fin n → ℝ) → ℝ
  factor : E → ℝ
  nz : ∀ a, factor a ≠ 0
  constant : ∀ i a x, B i *ᵥ x = 0 → value i a x = 0
  compute : ∀ i a x, (∀ j, x j ≠ 0 → T.degree (T.ord j) ≤ T.degree a.val) →
    value i a x = factor a.val * ∑ j, B i a j * x j

variable (D : T.Differential)

include hs in
theorem walsh_derivative (ha : a ≠ 0) (i : K) (x : Fin n → ℝ)
    (hx : ∀ j ∉ S, x j = 0 ∨ (T.ord j ≠ a ∧ T.degree (T.ord j) ≤ T.degree a)) :
    D.value i ⟨a,ha⟩ x = D.factor a * (T.scale a * ⟪(T.batch S hs).W.row i,(T.batch S hs).D x⟫) := by
  have hl : ∀ j, x j ≠ 0 → T.degree (T.ord j) ≤ T.degree a := by
    intro j hj
    by_cases hm : j ∈ S
    · rw [hs j hm]
    exact ((hx j hm).resolve_left hj).2
  rw [D.compute i _ x hl,T.eval_batch S hs,Finset.mul_sum (s := S)]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S) (f := fun j => B i ⟨a,ha⟩ j * x j) ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [T.top i j _ (hs j hj)]
    ring
  · intro j _ hj
    dsimp only
    rcases hx j hj with h|⟨hn,hl⟩
    · rw [h,mul_zero]
    · rw [T.lower i j ⟨a,ha⟩ hn hl,zero_mul]

include hs D in
theorem recover (ha : a ≠ 0) (i : K) (x : Fin n → ℝ)
    (hx : ∀ j ∉ S, x j = 0 ∨ (T.ord j ≠ a ∧ T.degree (T.ord j) ≤ T.degree a))
    (hz : B i *ᵥ x = 0) :
    ⟪(T.batch S hs).W.row i,(T.batch S hs).D x⟫ = 0 := by
  have he := D.constant i ⟨a,ha⟩ x hz
  rw [T.walsh_derivative S hs D ha i x hx] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (D.nz a))).resolve_left (T.nz a)

include hs in
theorem derivative_kernel [Nonempty K] (ha : a ≠ 0) (x : Fin n → ℝ)
    (hx : ∀ j ∉ S, x j = 0 ∨ (T.ord j ≠ a ∧ T.degree (T.ord j) ≤ T.degree a)) :
    (∀ i, D.value i ⟨a,ha⟩ x = 0) ↔ (T.batch S hs).D x = 0 := by
  constructor
  · intro hz
    have hh (i : K) : ⟪(T.batch S hs).W.row i,(T.batch S hs).D x⟫ = 0 := by
      have he := hz i
      rw [T.walsh_derivative S hs D ha i x hx] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (D.nz a))).resolve_left (T.nz a)
    have h := (T.batch S hs).W.isometry ((T.batch S hs).D x)
    simp [hh,Fintype.card_ne_zero] at h
    exact h
  intro hz i
  rw [T.walsh_derivative S hs D ha i x hx,hz]
  simp

end LeadingTable
end
end AHT.Common.Pairing
