import AHT.Common.Pairing.Mean

/-! # A test of positive mean in each nonempty BRS test class -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open AHT.Common.BRS AHT.Common.Support MeasureTheory Grid Tree

variable {κ d q t L s u : ℕ} {ι : Type} [Fintype ι]

theorem free_zero (κ d q t : ℕ) : 0 ∈ free κ d q t := by
  simp [mem_free,budget,cost]

theorem fits_free (h : 2 * (t / 2^q) < 2^L) : Fits κ L (free κ d q t) := by
  intro v hv a
  have hc := cost_bound ((Finset.single_le_sum (f := fun i => cost κ q (v i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans (mem_free.mp hv))
  omega

theorem fits_test (h : Fits κ L (free κ d q t)) : Fits κ L (test κ d q t) :=
  fun _ hv => h _ (Finset.mem_filter.mp hv).1

theorem order_test [NeZero κ] {v : BRS.Index d} (hv : v ∈ test κ d q t)
    (a : Fin d) : κ ≤ v a := by
  by_contra! h
  have hh := (Finset.mem_filter.mp hv).2 a
  simp [Nat.sub_eq_zero_of_le h.le,digits,NeZero.ne κ] at hh

theorem cost_mono (κ q : ℕ) : Monotone (cost κ q) := by
  intro a b h
  by_cases ha : a ≤ κ
  · exact (show cost κ q a = 0 from if_pos ha).trans_le (Nat.zero_le _)
  · rw [cost,cost,if_neg ha,if_neg (by omega)]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.log_mono_right (Nat.sub_le_sub_right h _)) _)) _

theorem extract_test [NeZero κ] (h : (test κ d q t).Nonempty) :
    ∃ v ∈ test κ d q t, ∀ j, (digits (v j-κ)).card = κ := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hv
  choose D hd hc using fun j => Finset.exists_subset_card_eq (hs j)
  let b := fun j => κ + ∑ n ∈ D j, 2^n
  have hb (j : Fin d) : (digits (b j-κ)).card = κ := by
    rw [show b j - κ = ∑ n ∈ D j, 2^n from Nat.add_sub_cancel_left _ _,
      digits,Finset.toFinset_bitIndices_sum_two_pow,hc]
  refine ⟨b,Finset.mem_filter.mpr ⟨mem_free.mpr ?_,fun j => (hb j).ge⟩,hb⟩
  refine le_trans ?_ (mem_free.mp hf)
  refine Finset.sum_le_sum fun j _ => cost_mono _ _ ?_
  have hl := Finset.sum_le_sum_of_subset (f := fun n => 2^n) (hd j)
  rw [digits,Finset.sum_toFinset_bitIndices_two_pow] at hl
  exact (Nat.add_le_add_left hl _).trans_eq (Nat.add_sub_of_le (order_test hv j))

theorem test_witness [NeZero κ] (h : (test κ d q t).Nonempty)
    (hf : Fits κ L (test κ d q t)) :
    ∃ v ∈ test κ d q t, (∫ x, column κ L v x ∂uniformCube d) ≠ 0 := by
  obtain ⟨v,hv,hc⟩ := extract_test h
  exact ⟨v,hv,(column_mean (order_test hv) (fun j =>
    (digitSet_card (hf _ hv j)).trans (hc j))).ne'⟩

variable [NeZero κ] [NeZero d] (e : ι ≃ (Fin d → Fin (2^u))) (hq : 1 < 2^u)
    (i : ι)

omit [NeZero d] in
include hq in
theorem picked_free (h : Fits κ (u*s) (free κ d q t)) :
    FreeOn e κ (picked (s := s) i) (columns κ (u*s) (free κ d q t)) :=
  system_free e hq (Equiv.refl _) (fun _ => i) h (free_zero _ _ _ _)

include hq in
theorem picked_test (h : Fits κ (u*s) (test κ d q t))
    (hn : (test κ d q t).Nonempty) :
    TestOn e κ (picked (s := s) i) (columns κ (u*s) (test κ d q t)) := by
  obtain ⟨v,hv,hv'⟩ := test_witness hn h
  exact system_test e hq (Equiv.refl _) (fun _ => i) h (fun _ => order_test) hv hv'

omit [NeZero d] in
include hq in
theorem partner_free (h : Fits κ (u*s) (free κ d q t)) (T : PermTree ι) :
    FreeOn e κ (partner T ∘ picked (s := s) i) (columns κ (u*s) (free κ d q t)) := by
  obtain ⟨σ,r,hr⟩ := partner_picked T i s
  rw [show partner T ∘ picked (s := s) i = _ from funext hr]
  exact system_free e hq σ r h (free_zero _ _ _ _)

include hq in
theorem partner_test (h : Fits κ (u*s) (test κ d q t))
    (hn : (test κ d q t).Nonempty) (T : PermTree ι) :
    TestOn e κ (partner T ∘ picked (s := s) i) (columns κ (u*s) (test κ d q t)) := by
  obtain ⟨σ,r,hr⟩ := partner_picked T i s
  obtain ⟨v,hv,hv'⟩ := test_witness hn h
  rw [show partner T ∘ picked (s := s) i = _ from funext hr]
  exact system_test e hq σ r h (fun _ => order_test) hv hv'

end
end AHT.Common.Pairing.Walsh
