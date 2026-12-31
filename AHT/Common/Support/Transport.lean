import AHT.Common.Support.Proposition
import AHT.Common.Kernel.Strength

/-! The explicit transition construction discharges the realization
requirement. The remaining pairing problem concerns a single bijection
and the two large-block estimates. -/
noncomputable section
open MeasureTheory Set AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ θ k d u : ℕ} [NeZero κ] [NeZero θ] [NeZero k]
    {O : Order κ k} {P : Order θ d}

def TransportPairing (O : Order κ k) (P : Order θ d) (u : ℕ) :=
  ∀ c ∈ Ioo (0:ℝ) 1, ∃ F : Iso (uniformCube k) (uniformCube d),
    ∃ β > (0:ℝ), ∃ J₀ : ℕ,
    (∀ n ≥ J₀, Geometry.Pairs (Kernel.transport F u c)
      ((brs O).upper n) ((brs P).lower (10*n)) β) ∧
    (∀ n ≥ J₀, Geometry.Pairs (ContinuousLinearMap.adjoint (Kernel.transport F u c))
      ((brs P).upper (retained n)) ((brs O).lower n) β)

theorem TransportPairing.toDesign (hu : 0 < u) (h : TransportPairing O P u) :
    Nonempty (PairedDesign O P) := by
  obtain ⟨g⟩ := detail_exists κ (2*κ) Nat.lt_two_pow_self
  obtain ⟨c,hc,r⟩ := Kernel.choose_transition (w := d) g O hu
  obtain ⟨F,β,hβ,J₀,hf,hb⟩ := h c hc
  exact ⟨β,J₀,Kernel.transport F u c,
    ⟨hβ,Kernel.transport_norm F u (Ioo_subset_Icc_self hc),hf,hb⟩,_,u,hu,g,r F⟩

end AHT.Common.Support
