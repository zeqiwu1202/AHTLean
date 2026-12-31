import AHT.Common.Walsh.Branching
import AHT.Common.Support.Assembly
import AHT.Common.Support.Transport

/-! Existence of both projection bounds on the original complete levels.
All dimensions, polynomial degrees and tie orders are arbitrary. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}
open AHT.Common.Support
variable {θ w : ℕ} [NeZero d] [NeZero w] [NeZero κ] [NeZero θ]

theorem transport_pairing (O : BRS.Order κ d) (P : BRS.Order θ w) :
    ∃ r : ℕ, 0 < r ∧ TransportPairing O P r := by
  obtain ⟨u,v,B,hpu,_,hB,hk,hl,hx,hw⟩ := branching κ θ d w
  obtain ⟨hI,hu⟩ := branches hB hk
  letI : Nontrivial (Fin B) := hI
  have hv := (branches hB hl).2
  letI : TopologicalSpace (Equiv.Perm (Fin B)) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fin B)) := ⟨rfl⟩
  let e := numbering hx
  let g := numbering hw
  refine ⟨u,hpu,fun c hc => ?_⟩
  obtain ⟨b,hb,T,J₀,s,h⟩ := choose_blocks e hu g hv O P hk hl hB hx hw hc
  exact ⟨Grid.pairing e hu g hv T,c*b,mul_pos hc.1 hb,J₀,
    paired_of_blocks e hu g hv O P hb hc T J₀ s h⟩

end AHT.Common.Pairing.Walsh
