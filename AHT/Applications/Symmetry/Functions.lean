import AHT.Applications.Symmetry.Aggregate
import AHT.Common.Spline.Constant

/-! The actual quadratic BRS functions. Normalization uses the number
of distinct tensor terms, including when blocks repeat. -/
open Real
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C]
variable {g : C → G} {S : Finset (Multi p v C)}

def factor (i : ℕ) : C(ℝ,ℝ) := if i = 0 then 1 else ψ 2 i

theorem factor_rep (i : ℕ) : rep (factor i) = rep (ψ 2 i) := by
  unfold factor
  split
  · subst i; exact (first_ψ 2).symm
  · rfl

@[simp] theorem leading (x : ℝ) : factor 0 x = 1 := by simp [factor]

def term (k : Multi p v C) (x : Data p v C) := ∏ i, factor (k i) (x i)

def averaged (S : Finset (Multi p v C)) : Data p v C → ℝ :=
  (√(#S:ℝ))⁻¹ • ∑ k ∈ S, term k

theorem averaged_apply (x : Data p v C) :
    averaged S x = (√(#S:ℝ))⁻¹ * ∑ k ∈ S, term k x := by
  simp [averaged,Finset.sum_apply]

def Invariant (g : C → G) (f : Data p v C → ℝ) :=
  ∀ σ, labelPreserving g σ → ∀ x, f (move σ x) = f x

def Stable (g : C → G) (S : Finset (Multi p v C)) :=
  ∀ σ, labelPreserving g σ → ∀ k ∈ S, move σ k ∈ S

theorem term_move (k : Multi p v C) (x : Data p v C) (σ : Equiv.Perm C) :
    term (move σ k) (move σ x) = term k x :=
  Fintype.prod_equiv (block p v σ) _ _ fun _ => rfl

theorem averaged_invariant (hS : Stable g S) : Invariant g (averaged S) := by
  classical
  intro σ hσ x
  have he : S.image (move σ) = S := by
    ext k
    rw [mem_image]
    refine ⟨?_,fun hk => ⟨_,hS _ hσ.inverse _ hk,move_inverse σ.symm k⟩⟩
    rintro ⟨l,hl,rfl⟩
    exact hS _ hσ _ hl
  rw [averaged_apply,averaged_apply]
  congr 1
  conv_lhs => arg 1; rw [← he]
  rw [sum_image (move_injective σ).injOn]
  simp_rw [term_move]

variable [DecidableEq C] [DecidableEq G]
variable {r : G} {s : Finset C}

def component (m : BRS.Index v) (x : Data p v C) (i : C) :=
  ∏ a, factor (m a) (x (.inr (i,a)))

theorem term_pair (m : BRS.Index v) (x : Data p v C) :
    term (fill p s m) x = ∏ j ∈ s, component m x j := by
  rw [term,Fintype.prod_sum_type,Fintype.prod_prod_type]
  have hh (j : C) : (∏ a : Fin v, factor (fill p s m (.inr (j,a))) (x (.inr (j,a)))) =
      if j ∈ s then component m x j else 1 := by
    by_cases hj : j ∈ s <;> simp [fill,hj,component]
  rw [show (∏ i : Fin p, factor (fill p s m (.inl i)) (x (.inl i))) = 1 by simp [fill],
    one_mul]
  simp_rw [hh]
  rw [← prod_filter,show univ.filter (· ∈ s) = s by ext; simp]

theorem stable_combined (p v t : ℕ) (g : C → G) (r : G) :
    Stable g (combined p v g r t) := by
  intro σ hσ k hk
  obtain ⟨m,hm,s,hs,rfl⟩ := mem_combined.mp hk
  exact mem_combined.mpr ⟨m,hm,_,pairs_move hσ.inverse hs,(move_fill _).symm⟩

theorem normalized_sum (g : C → G) (r : G) (ht : 0 < t) (x : Data p v C) :
    averaged (combined p v g r t) x =
      (√(((#(group g r)).choose 2:ℝ) * count v t))⁻¹ *
      ∑ m ∈ shell v t, ∑ s ∈ pairs g r, ∏ j ∈ s, component m x j := by
  rw [averaged_apply,combined_card p g r v ht,Nat.cast_mul,combined,
    sum_image (fill_inj _ _ _ _ ht),sum_product]
  simp_rw [term_pair]

theorem inner_sum (hs : s ∈ pairs g r) {m : BRS.Index v} (hm : 0 < BRS.total 2 m)
    (x : Data p v C) :
    (∑ u ∈ pairs g r, ∏ j ∈ u, component m x j) =
      √((#(group g r)).choose 2:ℝ) * averaged (orbit g (fill p s m)) x := by
  have hc : 0 < (#(group g r)).choose 2 := by
    rw [← pairs_card]; exact card_pos.mpr ⟨_,hs⟩
  have hh : orbit g (fill p s m) = pairSet p g r m := pair_orbit hs p m
  rw [hh,averaged_apply,pairSet_card p g r hm,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul,pairSet,sum_image]
  · simp_rw [term_pair]
  intro i _ j _ hij
  exact recover_pair hm hm hij

theorem decomposition (h : Eligible g r v t) (p : ℕ) :
    averaged (combined p v g r t) =
      (√(count v t:ℝ))⁻¹ • ∑ m ∈ shell v t, averaged (pairSet p g r m) := by
  obtain ⟨s,hs⟩ := h.pair
  have hc := Nat.choose_pos h.enough
  ext x
  rw [normalized_sum g r h.1,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Real.sqrt_mul (by positivity)]
  have he (m : BRS.Index v) (hm : m ∈ shell v t) :
      (∑ u ∈ pairs g r, ∏ j ∈ u, component m x j) =
        √((#(group g r)).choose 2:ℝ) * averaged (pairSet p g r m) x := by
    have ht : 0 < BRS.total 2 m := by rw [BRS.mem_exact.mp hm]; exact h.1
    exact (inner_sum hs ht x).trans (by rw [pair_orbit hs]; rfl)
  rw [sum_congr rfl he,← mul_sum,← mul_assoc,mul_inv_rev,mul_assoc _ _ (√((#(group g r)).choose 2:ℝ)),
    inv_mul_cancel₀ (by positivity),mul_one]

end AHT.Applications.Symmetry
