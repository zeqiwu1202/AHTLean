import AHT.Common.Pairing.FunctionNorm

/-! # Local test inequalities for both transport directions -/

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

def RegularLeft (κ θ s : ℕ) (t : PermTree ι) (b c : ℝ)
    (U : Finset (BRS.Index d)) (V : Finset (BRS.Index w)) :=
  ∀ x ∈ space κ (u*s) U, ∃ y ∈ space θ (v*s) V,
    ‖y‖ ≤ ‖x‖ ∧ b * ‖x‖^2 ≤ ⟪transport (pairing e hu g hv t) u c x,y⟫

def RegularRight (κ θ s : ℕ) (t : PermTree ι) (b c : ℝ)
    (U : Finset (BRS.Index d)) (V : Finset (BRS.Index w)) :=
  ∀ y ∈ space θ (v*s) V, ∃ x ∈ space κ (u*s) U,
    ‖x‖ ≤ ‖y‖ ∧ b * ‖y‖^2 ≤ ⟪transport (pairing e hu g hv t) u c x,y⟫

variable {U : Finset (BRS.Index d)} {V : Finset (BRS.Index w)} {b c C : ℝ} {t : PermTree ι}

theorem regular_left (hp : 0 < C) (hU : familySize (basis κ (u*s) U) ≤ C)
    (hV : familySize (basis θ (v*s) V) ≤ C) (hb : 0 < b)
    (hm : ∀ z : Vec U.card, b * ‖z‖ ≤ ‖(matrix e hu g hv κ θ s U V c t).toLpLin 2 2 z‖) :
    RegularLeft e hu g hv κ θ s t (b / (C*C)) c U V :=
  local_test (transport (pairing e hu g hv t) u c) _ _ _ (fun _ _ => rfl) hp hp hU hV hb hm

theorem regular_right (hp : 0 < C) (hU : familySize (basis κ (u*s) U) ≤ C)
    (hV : familySize (basis θ (v*s) V) ≤ C) (hb : 0 < b)
    (hm : ∀ z : Vec V.card, b * ‖z‖ ≤ ‖(matrix e hu g hv κ θ s U V c t)ᵀ.toLpLin 2 2 z‖) :
    RegularRight e hu g hv κ θ s t (b / (C*C)) c U V := by
  let T := transport (pairing e hu g hv t) u c
  let N := matrix e hu g hv κ θ s U V c t
  have he (i : Fin U.card) (j : Fin V.card) :
      Nᵀ i j = ⟪ContinuousLinearMap.adjoint T (basis θ (v*s) V j),basis κ (u*s) U i⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm]
    rfl
  intro y hy
  obtain ⟨x,hx,hn,hi⟩ := local_test _ _ _ _ he hp hp hV hU hb hm y hy
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm] at hi
  exact ⟨x,hx,hn,hi⟩

end
end AHT.Common.Pairing.Walsh
