import AHT.Common.Pairing.Tree
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compactness for the tree argument -/

namespace AHT.Common.Pairing.Tree
noncomputable section

open Filter Topology

variable {ι A : Type} [TopologicalSpace A]

theorem cylinder {t : Tree ι A} {S : Set (Tree ι A)} (h : S ∈ 𝓝 t) :
    ∃ n : ℕ, ∀ u, Agree n t u → u ∈ S := by
  rw [nhds_pi,Filter.mem_pi'] at h
  obtain ⟨I,V,hV,h⟩ := h
  refine ⟨I.sup List.length + 1,fun u hu => h ?_⟩
  intro w hw
  rw [← hu w (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw))]
  exact mem_of_mem_nhds (hV w)

theorem continuous_atPath (p : List ι) :
    Continuous (fun t : Tree ι A => atPath t p) :=
  continuous_pi fun w => continuous_apply (p++w)

theorem continuous_child (i : ι) :
    Continuous (fun t : Tree ι A => child t i) :=
  continuous_pi fun w => continuous_apply (i::w)

variable [DecidableEq ι]

theorem continuous_replace (p : List ι) :
    Continuous (fun z : Tree ι A × Tree ι A => replace p z.1 z.2) := by
  induction p with
  | nil => exact continuous_snd
  | cons i p ih =>
    refine continuous_pi fun w => ?_
    cases w with
    | nil =>
      change Continuous (fun z : Tree ι A × Tree ι A => z.1 [])
      exact (continuous_apply []).comp continuous_fst
    | cons j w =>
      change Continuous (fun z : Tree ι A × Tree ι A =>
        Function.update (child z.1) i (replace p (child z.1 i) z.2) j w)
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact (continuous_apply w).comp (ih.comp
          (((continuous_child i).comp continuous_fst).prodMk continuous_snd))
      · simp only [Function.update_of_ne hj]
        exact (continuous_apply (j::w)).comp continuous_fst

theorem pos_compact {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    (g : X → ℝ) (hg : Continuous g) (hp : ∀ x ∈ S, 0 < g x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ S, r ≤ g x := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,h⟩ := hS.exists_isMinOn hn hg.continuousOn
    exact ⟨min 1 (g x),lt_min one_pos (hp x hx),min_le_left _ _,
      fun _ hu => (min_le_right _ _).trans (h hu)⟩
  · exact ⟨1,one_pos,le_rfl,fun _ hx => False.elim (hn ⟨_,hx⟩)⟩

end
end AHT.Common.Pairing.Tree

namespace AHT.Common.Pairing

theorem finite_positive {α : Type} (S : Finset α) (f : α → ℝ) (h : ∀ x ∈ S, 0 < f x) :
    ∃ e, 0 < e ∧ ∀ x ∈ S, e ≤ f x := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := S.exists_min_image f hn
    exact ⟨f x,h x hx,hm⟩
  · exact ⟨1,one_pos,fun _ hx => False.elim (hn ⟨_,hx⟩)⟩

end AHT.Common.Pairing
