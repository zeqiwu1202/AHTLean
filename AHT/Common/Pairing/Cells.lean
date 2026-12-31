import AHT.Common.Pairing.FormGraft

/-! # Restrictions to a paired cube are exact rescaled subtree maps -/

namespace AHT.Common.Pairing
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.LowerBound.Bump Address Tree

variable {ι : Type} {s : ℕ}

namespace Tree

theorem partner_append (t : PermTree ι) (p u : List ι) :
    partner t (p ++ u) = partner t p ++ partner (atPath t p) u := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    rw [List.cons_append,partner,partner,List.cons_append,ih]
    rfl

theorem partner_perm [Finite ι] (t : PermTree ι) (s : ℕ) :
    ∃ σ : Equiv.Perm (Fin s → ι), ∀ v, partner t (List.ofFn v) = List.ofFn (σ v) := by
  have h (v : Fin s → ι) : ∃ w : Fin s → ι, partner t (List.ofFn v) = List.ofFn w := by
    let L := partner t (List.ofFn v)
    have hl : L.length = s := (partner_length t _).trans List.length_ofFn
    exact ⟨fun i => L.get (i.cast hl.symm),by
      change L = _
      generalize L = l at hl ⊢
      cases hl
      exact (List.ofFn_get _).symm⟩
  choose σ hσ using h
  have hi : Function.Injective σ := fun v w he => List.ofFn_injective
    (partner_injective t ((hσ v).trans ((congrArg _ he).trans (hσ w).symm)))
  exact ⟨Equiv.ofBijective σ ⟨hi,Finite.surjective_of_injective hi⟩,hσ⟩

def picked (i : ι) (v : Fin s → ι) := List.ofFn v ++ [i]

theorem picked_length (i : ι) (v : Fin s → ι) : (picked i v).length = s+1 := by
  simp [picked]

theorem picked_injective (i : ι) : Function.Injective (picked (s := s) i) :=
  fun _ _ he => List.ofFn_injective (List.append_cancel_right he)

theorem partner_picked [Finite ι] (t : PermTree ι) (i : ι) (s : ℕ) :
    ∃ (σ : Equiv.Perm (Fin s → ι)) (a : (Fin s → ι) → ι), ∀ v,
      partner t (picked i v) = picked (a v) (σ v) := by
  obtain ⟨σ,hσ⟩ := partner_perm t s
  refine ⟨σ,fun v => atPath t (List.ofFn v) [] i,fun v => ?_⟩
  rw [picked,picked,partner_append,hσ]
  rfl

end Tree
namespace Grid

variable {d d' q r : ℕ} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)

theorem inCell_append (p u : List ι) :
    inCell e (p ++ u) = inCell e p ∘ inCell e u := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [List.cons_append,inCell,inCell,ih,Function.comp_assoc]

theorem ae_open (d : ℕ) : ∀ᵐ x ∂uniformCube d, x ∈ (Box.unit d).region := by
  rw [← unit_eq]
  exact ae_restrict_mem (Box.unit d).opened.measurableSet

include hq in
theorem inCell_preserves_null (p : List ι) :
    Measure.QuasiMeasurePreserving (inCell e p) (uniformCube d) (uniformCube d) := by
  induction p with
  | nil => exact Measure.QuasiMeasurePreserving.id _
  | cons i p ih =>
    have h := box_transport hq (e i)
    have hr : Measure.QuasiMeasurePreserving (rescale (e i)) (uniformCube d)
        (uniformCube d) := by
      refine ⟨h.measurable,?_⟩
      rw [h.map_eq]
      exact Measure.smul_absolutelyContinuous.trans
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (box_sub hq _) le_rfl))
    exact hr.comp ih

include hq in
theorem inCell_open (p : List ι) :
    MapsTo (inCell e p) (Box.unit d).region (Box.unit d).region := by
  induction p with
  | nil => exact mapsTo_id _
  | cons i p ih =>
    intro x hx k _
    have hk : inCell e p x k ∈ Ioo (0:ℝ) 1 := ih hx k trivial
    have hj : ((e i k).val:ℝ)+1 ≤ q := by exact_mod_cast (e i k).isLt
    have hh : (0:ℝ) < q := by positivity
    change ((e i k).val + inCell e p x k) / (q:ℝ) ∈ Ioo (0:ℝ) 1
    exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hk.1) hh,
      (div_lt_one hh).mpr ((add_lt_add_right hk.2 _).trans_le hj)⟩

theorem decode_rescale (i : ι) {x : Point d} (hx : x ∈ (Box.unit d).region) :
    decode e hq (rescale (e i) x) = cons (i,decode e hq x) := by
  have h := split_join e hq i hx
  rw [decode_cons e hq (rescale _ _)]
  exact congrArg (fun z => cons (z.1,decode e hq z.2)) h

variable (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

theorem pairing_inCell (t : PermTree ι) (p : List ι)
    {x : Point d} (hx : x ∈ (Box.unit d).region) :
    (pairing e hq g hr t).toFun (inCell e p x) =
      inCell g (partner t p) ((pairing e hq g hr (atPath t p)).toFun x) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    rw [inCell,Function.comp_apply,pairing_apply,decode_rescale e hq i (inCell_open e hq p hx),
      route_cons,coding_cons g hr,partner,inCell,Function.comp_apply]
    exact congrArg _ (ih (child t i))

end Grid
end
end AHT.Common.Pairing
