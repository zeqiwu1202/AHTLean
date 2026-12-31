import AHT.Common.Pairing.Directions

/-! # A single infinite tree for all the cube integrals in both directions -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open AHT.LowerBound.Bump Tree Matrix

variable {d d' q r κ κ' m n : ℕ} {ι K : Type}
    (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)
    [Fintype K] [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

/-- Local integral matrices, with rows and columns in either orientation.
Only the instrument-side functions are required to be continuous. -/
inductive LocalPair (κ κ' : ℕ) (path : K → List ι) (m n : ℕ) :
    (PermTree ι → Mat m n) → Prop
  | forward {f : Fin n → Point d → ℝ} {h : Fin m → Point d' → ℝ}
      (hf : ∀ b, Admissible (f b)) (hh : ∀ a, Continuous (h a))
      (hm : 2 * n ≤ m) (hb : FreeOn e κ path f)
      (ha : ∀ t : PermTree ι, TestOn g κ' (partner t ∘ path) h) :
      LocalPair κ κ' path m n (localMatrix e hq g hr f h)
  | backward {f : Fin m → Point d → ℝ} {h : Fin n → Point d' → ℝ}
      (hf : ∀ b, Admissible (f b)) (hh : ∀ a, Continuous (h a))
      (hm : 2 * n ≤ m) (ha : TestOn e κ path f)
      (hb : ∀ t : PermTree ι, FreeOn g κ' (partner t ∘ path) h) :
      LocalPair κ κ' path m n (fun t => (localMatrix e hq g hr f h t)ᵀ)

variable [Nonempty K] [DecidableEq ι]

theorem uniform_forms [Nontrivial ι] [DecidableEq K] {J : Type} [Fintype J]
    (hk : κ < q) (hl : κ' < r) (path : K → List ι) (hi : Function.Injective path)
    {s : ℕ} (hp : ∀ i, (path i).length = s+1)
    {rows cols : J → ℕ} (N : ∀ j : J, PermTree ι → Mat (rows j) (cols j))
    (H : ∀ j, LocalPair e hq g hr κ κ' path _ _ (N j))
    (C : ∀ j, OrthoChart (N j)) :
    ∃ b : ℝ, 0 < b ∧ ∃ t, ∀ p j (v : Vec (C j).cols),
      b * ‖v‖ ≤ ‖((C j).change (N j (atPath t p))).toLpLin 2 2 v‖ := by
  refine select_grid e g hq hr hk hl path Finset.univ.toList (Finset.nodup_toList _) hp N ?_ ?_ C
  · intro j
    have h := H j
    generalize N j = L at h ⊢
    cases h with
    | forward hf hh => exact continuous_localMatrix e hq g hr (fun i => (hf i).integrable) hh
    | backward hf hh =>
      exact (continuous_localMatrix e hq g hr (fun i => (hf i).integrable) hh).matrix_transpose
  · intro j
    have h := H j
    generalize N j = L at h ⊢
    cases h with
    | forward hf hh hm hb ha =>
      exact forward_variation e hq g hr path hi hp hf
        (fun i => Admissible.of_continuous (hh i)) hm hb ha
    | backward hf hh hm ha hb =>
      exact reverse_variation e hq g hr path hi hp hf
        (fun i => Admissible.of_continuous (hh i)) hm ha hb

end
end AHT.Common.Pairing.Grid
