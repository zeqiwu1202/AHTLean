import AHT.Common.Pairing.OrthoLocal
import AHT.Common.Pairing.Regular

/-! # Simultaneous BRS lower bounds on every pair of cubes -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open MeasureTheory AHT.Common.Support AHT.Common.Kernel AHT.Common.BRS
open AHT.LowerBound.Bump Tree Grid Matrix
open scoped RealInnerProductSpace

variable {d w κ θ u v s : ℕ} {ι : Type}
    (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)
    (g : ι ≃ (Fin w → Fin (2^v))) (hv : 1 < 2^v)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

variable [Nontrivial ι] [DecidableEq ι] [NeZero d] [NeZero w] [NeZero κ] [NeZero θ]
    {J : Type} [Fintype J] {c : ℝ}

theorem uniform_local (hk : κ < 2^u) (hl : θ < 2^v)
    (U : J → Finset (BRS.Index d)) (V : J → Finset (BRS.Index w))
    (U' : J → Finset (BRS.Index d)) (V' : J → Finset (BRS.Index w)) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hU : ∀ j, ∃ q t, U j = free κ d q t) (hV : ∀ j, ∃ q t, V j = test θ w q t)
    (hU' : ∀ j, ∃ q t, U' j = test κ d q t) (hV' : ∀ j, ∃ q t, V' j = free θ w q t)
    (hX : ∀ j, Fits κ (u*s) (U j)) (hW : ∀ j, Fits θ (v*s) (V j))
    (hX' : ∀ j, Fits κ (u*s) (U' j)) (hW' : ∀ j, Fits θ (v*s) (V' j))
    (hm : ∀ j, 2 * (U j).card ≤ (V j).card)
    (hm' : ∀ j, 2 * (V' j).card ≤ (U' j).card) :
    ∃ b : ℝ, 0 < b ∧ ∃ t, ∀ p j (a : ℝ), a = 1 ∨ a = c →
      RegularLeft e hu g hv κ θ s (atPath t p) b a (U j) (V j) ∧
      RegularRight e hu g hv κ θ s (atPath t p) b a (U' j) (V' j) := by
  classical
  obtain ⟨i,hi⟩ := exists_ne (origin e)
  let A := Bool × Bool × J
  let scalar : Bool → ℝ := fun a => if a then c else 1
  have ha (a : Bool) : scalar a ≠ 0 := by cases a <;> simp [scalar,hc.1.ne']
  let rows : A → ℕ
    | (false,_,j) => (V j).card
    | (true,_,j) => (U' j).card
  let cols : A → ℕ
    | (false,_,j) => (U j).card
    | (true,_,j) => (V' j).card
  let N : ∀ z : A, PermTree ι → Mat (rows z) (cols z)
    | (false,a,j) => matrix e hu g hv κ θ s (U j) (V j) (scalar a)
    | (true,a,j) => fun t => (matrix e hu g hv κ θ s (U' j) (V' j) (scalar a) t)ᵀ
  have H : ∀ z : A, LocalPair e hu g hv κ θ (picked (s := s) i) _ _ (N z) := by
    rintro ⟨(_|_),a,j⟩
    · exact forward e hu g hv hi (ha a) (hU j) (hV j) (hX j) (hW j) (hm j)
    · exact backward e hu g hv hi (ha a) (hU' j) (hV' j) (hX' j) (hW' j) (hm' j)
  let goal : A → PermTree ι → ℝ → Prop
    | (false,a,j) => fun t b => RegularLeft e hu g hv κ θ s t b (scalar a) (U j) (V j)
    | (true,a,j) => fun t b => RegularRight e hu g hv κ θ s t b (scalar a) (U' j) (V' j)
  have hnorm (a : Bool) (t : PermTree ι) :
      ‖transport (pairing e hu g hv t) u (scalar a)‖ ≤ 1 := by
    apply transport_norm
    cases a
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨hc.1.le,hc.2.le⟩
  have charts : ∀ z : A, ∃ C : OrthoChart (N z), ∀ t b, 0 < b → C.Lower t b → goal z t b := by
    rintro ⟨(_|_),a,j⟩
    · exact orthogonal_chart (basis κ (u*s) (U j)) (basis θ (v*s) (V j))
        (fun t => transport (pairing e hu g hv t) u (scalar a)) (N (false,a,j))
        (fun _ _ _ => rfl) (hnorm a)
    · let L := fun t => ContinuousLinearMap.adjoint (transport (pairing e hu g hv t) u (scalar a))
      obtain ⟨C,hC⟩ := orthogonal_chart (basis θ (v*s) (V' j)) (basis κ (u*s) (U' j))
        L (N (true,a,j)) (fun t i j' => by
          unfold L
          rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm]
          rfl) (fun t => by rw [show ‖L t‖ = _ from ContinuousLinearMap.adjoint.norm_map _]
                            exact hnorm a t)
      refine ⟨C,fun t b hb hm y hy => ?_⟩
      obtain ⟨x,hx,hn,hi⟩ := hC t b hb hm y hy
      unfold L at hi
      rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm] at hi
      exact ⟨x,hx,hn,hi⟩
  choose C hC using charts
  obtain ⟨b,hb,t,ht⟩ := uniform_forms e hu g hv hk hl (picked (s := s) i) (picked_injective i)
    (picked_length i) N H C
  refine ⟨b,hb,t,fun p j r hr => ?_⟩
  have hrep : ∃ a, r = scalar a := by
    rcases hr with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨a,rfl⟩ := hrep
  exact ⟨hC (false,a,j) _ b hb (ht p (false,a,j)),hC (true,a,j) _ b hb (ht p (true,a,j))⟩

end
end AHT.Common.Pairing.Walsh
