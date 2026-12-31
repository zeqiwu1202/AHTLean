import AHT.Common.Pairing.FormSplit

/-! # Exact variation of a cube integral under subtree replacement -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open AHT.LowerBound.Bump Tree

variable {d q d' r : ℕ} {ι K : Type} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)

def inCell : List ι → Point d → Point d
  | [] => id
  | i::p => rescale (e i) ∘ inCell p

variable [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)] [DecidableEq ι]

theorem form_replace {f : Point d → ℝ} {h : Point d' → ℝ} (hf : Admissible f)
    (hh : Admissible h) (t y : PermTree ι) (p : List ι) :
    form e hq g hr f h (replace p t y) - form e hq g hr f h t =
      ((Fintype.card ι : ℝ)⁻¹)^p.length *
      (form e hq g hr (f ∘ inCell e p) (h ∘ inCell g (partner t p)) y -
       form e hq g hr (f ∘ inCell e p) (h ∘ inCell g (partner t p)) (atPath t p)) := by
  induction p generalizing t f h with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    rfl
  | cons i p ih =>
    rw [form_step e hq g hr hf hh (replace _ _ _),form_step e hq g hr hf hh t,
      ← mul_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp only [replace,node_nil,child_node,Function.update_self,List.length_cons,pow_succ',
        partner,inCell]
      rw [ih (hf.rescaled hq _) (hh.rescaled hr _) (child t i),mul_assoc]
      rfl
    · intro j _ hj
      simp only [replace,node_nil,child_node,Function.update_of_ne hj,sub_self]
    · simp

theorem form_graft_list {f : Point d → ℝ} {h : Point d' → ℝ} (hf : Admissible f)
    (hh : Admissible h) (t : PermTree ι) (path : K → List ι)
    (hpath : Function.Injective path) {s : ℕ} (hp : ∀ i, (path i).length = s)
    (y : K → PermTree ι) (l : List K) (hl : l.Nodup) :
    form e hq g hr f h (graft path l y t) - form e hq g hr f h t =
      ((Fintype.card ι : ℝ)⁻¹)^s *
      (l.map (fun i =>
        form e hq g hr (f ∘ inCell e (path i)) (h ∘ inCell g (partner t (path i))) (y i) -
        form e hq g hr (f ∘ inCell e (path i)) (h ∘ inCell g (partner t (path i)))
          (atPath t (path i)))).sum := by
  induction l with
  | nil => simp [graft]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hs := form_replace e hq g hr hf hh (graft path l y t) (y i) (path i)
    rw [hp,graft_untouched path hp y t hpath l hi,
      ← partner_agree (graft_agree path hp y t l) (hp i)] at hs
    rw [graft,List.map_cons,List.sum_cons,mul_add,← hs,← ih hl,sub_add_sub_cancel]

theorem form_graft [Fintype K] {f : Point d → ℝ} {h : Point d' → ℝ} (hf : Admissible f)
    (hh : Admissible h) (t : PermTree ι) (path : K → List ι)
    (hpath : Function.Injective path) {s : ℕ} (hp : ∀ i, (path i).length = s)
    (y : K → PermTree ι) :
    form e hq g hr f h (graft path Finset.univ.toList y t) - form e hq g hr f h t =
      ((Fintype.card ι : ℝ)⁻¹)^s *
      ∑ i, (form e hq g hr (f ∘ inCell e (path i)) (h ∘ inCell g (partner t (path i))) (y i) -
        form e hq g hr (f ∘ inCell e (path i)) (h ∘ inCell g (partner t (path i)))
          (atPath t (path i))) := by
  rw [form_graft_list e hq g hr hf hh t path hpath hp _ _ (Finset.nodup_toList _),
    Finset.sum_map_toList]

end
end AHT.Common.Pairing.Grid
