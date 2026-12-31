import AHT.Common.Pairing.Streams

/-! # The permutation-tree routing is a measure-preserving bijection -/

namespace AHT.Common.Pairing.Address
noncomputable section

open MeasureTheory Filter Topology

variable {ι : Type}

def tail (x : Address ι) : Address ι := fun n => x (n+1)

def route (t : PermTree ι) (x : Address ι) : Address ι
  | 0 => t [] (x 0)
  | n+1 => route (Tree.child t (x 0)) (tail x) n

def undo (t : PermTree ι) (y : Address ι) : Address ι
  | 0 => (t []).symm (y 0)
  | n+1 => undo (Tree.child t ((t []).symm (y 0))) (tail y) n

theorem cons_eta (x : Address ι) : cons (x 0,tail x) = x := by
  funext n
  cases n <;> rfl

theorem route_cons (t : PermTree ι) (i : ι) (x : Address ι) :
    route t (cons (i,x)) = cons (t [] i,route (Tree.child t i) x) := by
  funext n
  cases n <;> rfl

theorem undo_route (t : PermTree ι) (x : Address ι) : undo t (route t x) = x := by
  funext n
  induction n generalizing t x with
  | zero => simp [undo,route]
  | succ n ih =>
    rw [undo,route,Equiv.symm_apply_apply]
    exact ih (Tree.child t (x 0)) (tail x)

theorem route_undo (t : PermTree ι) (x : Address ι) : route t (undo t x) = x := by
  funext n
  induction n generalizing t x with
  | zero => simp [undo,route]
  | succ n ih =>
    rw [route,undo]
    exact ih (Tree.child t ((t []).symm (x 0))) (tail x)

def routing (t : PermTree ι) : Equiv.Perm (Address ι) :=
  ⟨route t,undo t,undo_route t,route_undo t⟩

section Topology
variable [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

omit [DiscreteTopology (Equiv.Perm ι)] in
theorem continuous_move {B : Type} [TopologicalSpace B] {g : B → ι} (hg : Continuous g)
    {t : B → PermTree ι} (ht : Continuous t) :
    Continuous (fun z => Tree.child (t z) (g z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  apply ((Tree.continuous_child (g z)).comp ht).continuousAt.congr
  have he : ∀ᶠ y in 𝓝 z, g y = g z := hg.continuousAt.eventually
    (show ∀ᶠ u in 𝓝 (g z), u = g z from (isOpen_discrete {g z}).mem_nhds rfl)
  exact he.mono fun y hy => by simp [hy]

theorem continuous_route :
    Continuous (fun z : PermTree ι × Address ι => route z.1 z.2) := by
  refine continuous_pi fun n => ?_
  induction n with
  | zero =>
    have h : Continuous (fun z : PermTree ι × Address ι => (z.1 [],z.2 0)) :=
      ((continuous_apply []).comp continuous_fst).prodMk ((continuous_apply 0).comp continuous_snd)
    exact (continuous_of_discreteTopology (f := fun z : Equiv.Perm ι × ι => z.1 z.2)).comp h
  | succ n ih =>
    exact ih.comp ((continuous_move ((continuous_apply 0).comp continuous_snd)
      continuous_fst).prodMk (continuous_pi fun k =>
        (continuous_apply (k+1)).comp continuous_snd))

theorem continuous_route_fixed (t : PermTree ι) : Continuous (route t) :=
  continuous_route.comp (continuous_const.prodMk continuous_id)

end Topology

section Measure
variable [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]

theorem integral_route_finite (t : PermTree ι) (f : Address ι → ℝ) (hf : Continuous f)
    (n : ℕ) (h : ∀ x y, (∀ k < n, x k = y k) → f x = f y) :
    (∫ x, f (route t x) ∂law ι) = ∫ x, f x ∂law ι := by
  induction n generalizing t f with
  | zero =>
    exact integral_congr_ae (Eventually.of_forall (fun x => h _ _ (by simp)))
  | succ n ih =>
    rw [integral_cons (f := fun x => f (route t x)) (hf.comp (continuous_route_fixed t)),integral_cons hf]
    congr 1
    refine Fintype.sum_equiv (t []) _ _ fun i => ?_
    simp only [route_cons]
    refine ih (Tree.child t i) (fun y => f (cons (t [] i,y)))
      (hf.comp (continuous_cons.comp (continuous_const.prodMk continuous_id))) ?_
    intro x y hxy
    refine h _ _ ?_
    rintro (_|k) hk
    · rfl
    · exact hxy k (Nat.lt_of_succ_lt_succ hk)

theorem preserving (t : PermTree ι) : MeasurePreserving (route t) (law ι) (law ι) := by
  have ht := continuous_route_fixed t
  refine ⟨ht.measurable,Measure.eq_infinitePi _ ?_⟩
  intro s U hU
  let S := (s : Set ℕ).pi U
  have hm : MeasurableSet S := MeasurableSet.pi (Set.to_countable _) (fun i _ => hU i)
  have hc : IsClopen S := by
    let f := fun x : Address ι => fun i : s => x i
    have hf : Continuous f := continuous_pi fun i => continuous_apply _
    have he : S = f ⁻¹' {u | ∀ i : s, u i ∈ U i} := by
      ext x
      exact ⟨fun h i => h i i.property,fun h i hi => h ⟨i,hi⟩⟩
    rw [he]
    exact (isClopen_discrete _).preimage hf
  have hd (x y : Address ι) (h : ∀ k < s.sup id + 1, x k = y k) :
      S.indicator (1 : Address ι → ℝ) x = S.indicator 1 y := by
    have he : x ∈ S ↔ y ∈ S := by
      have hh (i : ℕ) (hi : i ∈ s) : x i = y i :=
        h i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      exact ⟨fun h i hi => (hh i hi) ▸ h i hi,fun h i hi => (hh i hi).symm ▸ h i hi⟩
    by_cases hx : x ∈ S <;> simp [Set.indicator,← he,hx]
  have hcont : Continuous (S.indicator (1 : Address ι → ℝ)) :=
    hc.continuous_indicator continuous_const
  rw [← Measure.infinitePi_pi (fun _ : ℕ => atom ι) (t := U) (fun i _ => hU i)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((law ι).map (route t)).real S = (law ι).real S
  rw [← integral_indicator_one hm,← integral_indicator_one hm,
    integral_map ht.aemeasurable hcont.aestronglyMeasurable]
  exact integral_route_finite t _ hcont _ hd

end Measure
end
end AHT.Common.Pairing.Address
