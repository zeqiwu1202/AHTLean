import AHT.Common.Pairing.Expectation

/-! # Exact zero means for all centered monomials of coded addresses -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open Address MeasureTheory

variable {ι δ : Type} [Fintype δ] [DecidableEq δ] {q κ : ℕ} (e : ι ≃ (δ → Fin q))

theorem sum_cells [Fintype ι] (hq : 0 < q) :
    ∑ i, childMean (e i) = (0 : Index δ κ → ℝ) :=
  (e.sum_comp childMean).trans (childMean_sum hq)

theorem span_cells (hq : κ < q) :
    Submodule.span ℝ (Set.range (fun i => childMean (e i) : ι → Index δ κ → ℝ)) = ⊤ := by
  rw [show (fun i => childMean (e i) : ι → Index δ κ → ℝ) = childMean ∘ e from rfl,
    Set.range_comp,e.surjective.range_eq,Set.image_univ]
  exact childMean_span hq

variable [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]

theorem signal_zero (hq : 1 < q) (a : Index δ κ) :
    (∫ x, signal e x a ∂law ι) = 0 := by
  let m := fun b : Index δ κ => ∫ x, signal e x b ∂law ι
  let L := triangular (κ := κ) e hq
  have h (b : Index δ κ) : m b = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, (childMean (e i) b + ∑ d, childMatrix (e i) b d * m d) := by
    unfold m
    rw [integral_cons (continuous_signal e hq b)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [signal_cons e hq]
    exact integral_expand (continuous_signal e hq) _ _
  have ht (n : ℕ) : ∀ b, L.degree b < n → m b = 0 := by
    induction n with
    | zero => intro b hb; omega
    | succ n ih =>
      intro b hb
      have he (i : ι) : ∑ d, childMatrix (e i) b d * m d = L.scale b * m b := by
        rw [Finset.sum_eq_single b,L.diag i b]
        · intro d _ hd
          rcases lt_or_ge (L.degree d) (L.degree b) with hh | hh
          · rw [ih d (by omega),mul_zero]
          · rw [L.lower i _ _ hd.symm hh,zero_mul]
        · simp
      have hs := congrFun (sum_cells (κ := κ) e (Nat.zero_lt_of_lt hq)) b
      rw [Finset.sum_apply,Pi.zero_apply] at hs
      have hz := h b
      have hp : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      simp only [he,Finset.sum_add_distrib,hs,zero_add,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,inv_mul_cancel_left₀ hp] at hz
      exact (mul_eq_zero.mp (by rw [one_sub_mul,← hz,sub_self] :
        (1 - L.scale b)*m b = 0)).resolve_left (sub_pos.mpr (L.lt b)).ne'
  exact ht (L.degree a + 1) a (Nat.lt_succ_self _)

variable [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

omit [DecidableEq δ] in
theorem integral_route (t : PermTree ι) {f : Address ι → ℝ} (hf : Continuous f) :
    (∫ x, f (route t x) ∂law ι) = ∫ x, f x ∂law ι := by
  rw [← integral_map (continuous_route_fixed t).aemeasurable hf.aestronglyMeasurable,
    (preserving t).map_eq]

theorem routed_zero (hq : 1 < q) (t : PermTree ι) (a : Index δ κ) :
    (∫ x, signal e (route t x) a ∂law ι) = 0 :=
  (integral_route t (continuous_signal e hq a)).trans (signal_zero e hq a)

end
end AHT.Common.Pairing.Grid
