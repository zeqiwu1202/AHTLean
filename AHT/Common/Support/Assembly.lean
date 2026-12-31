import AHT.Common.Support.CellTest

/-! # Two global projection bounds on the transport

The same permutation handles all cells at each depth and both
inequalities. The factor from normalized local volume cancels. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open AHT.Common.Pairing.Tree AHT.Common.Kernel
open scoped RealInnerProductSpace
namespace AHT.Common.Support

open BRS Spline

theorem part_compare {ι : Type} {d w q k l : ℕ} {b : ℝ}
    (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    (g : ι ≃ (Fin w → Fin k)) (hk : 1 < k)
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
    (hb : 0 < b) (σ : Equiv.Perm (Fin l → ι)) (x : CubeL2 d) (y : CubeL2 w)
    (h : ∀ p : Fin l → ι, b * ‖part e hq (List.ofFn p) x‖ ≤
      ‖part g hk (List.ofFn (σ p)) y‖) :
    b * ‖x‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι : ℝ)^l)
  rw [mul_pow,mul_left_comm,← part_energy e hq,← part_energy g hk,
    ← Equiv.sum_comp σ (fun p => ‖part g hk (List.ofFn p) y‖^2),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hb.le (norm_nonneg _)) (h i) _

variable {ι : Type} {d w κ θ u v : ℕ}
    (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)
    (g : ι ≃ (Fin w → Fin (2^v))) (hv : 1 < 2^v)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]
    [NeZero d] [NeZero κ] [NeZero θ]
    (O : BRS.Order κ d) (P : BRS.Order θ w)
    {t : PermTree ι} {b c : ℝ} {n l s : ℕ}

theorem paired_of_blocks (hb : 0 < b) (hc : c ∈ Ioo (0:ℝ) 1)
    (t : PermTree ι) (J₀ s : ℕ) (h : ∀ n ≥ J₀, ∃ l, Blocks e hu g hv O P t b c n l s) :
    (∀ n ≥ J₀, Geometry.Pairs (transport (pairing e hu g hv t) u c)
      ((brs O).upper n) ((brs P).lower (10*n)) (c*b)) ∧
    (∀ n ≥ J₀, Geometry.Pairs (ContinuousLinearMap.adjoint (transport (pairing e hu g hv t) u c))
      ((brs P).upper (retained n)) ((brs O).lower n) (c*b)) := by
  constructor
  · intro n hn x hx
    obtain ⟨l,H⟩ := h n hn
    obtain ⟨σ,hσ⟩ := partner_perm t l
    rw [mul_comm c b,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (smooth_lower hc u x) hb.le).trans
      (part_compare e hu g hv hb σ _ _
        (fun p => test_forward e hu g hv O P hb hc H p _ (hσ p) x hx))
  · intro n hn y hy
    obtain ⟨l,H⟩ := h n hn
    obtain ⟨σ,hσ⟩ := partner_perm t l
    have he : c * ‖y‖ ≤ ‖ContinuousLinearMap.adjoint (transport (pairing e hu g hv t) u c) y‖ := by
      rw [transport_adj]
      exact ((congrArg (c * ·) ((lift (pairing e hu g hv t).symm).norm_map y)).symm.le).trans
        (smooth_lower hc _ _)
    rw [mul_comm c b,mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hb.le).trans
      (part_compare e hu e hu hb (Equiv.refl (Fin l → ι)) _ _
        (fun p => test_backward e hu g hv O P hb hc H p _ (hσ p) y hy))

end AHT.Common.Support
