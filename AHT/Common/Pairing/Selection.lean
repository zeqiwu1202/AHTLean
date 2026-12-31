import AHT.Common.Pairing.Compact

/-! # Extending the constraints to an infinite tree by compactness -/

namespace AHT.Common.Pairing.Tree
noncomputable section

variable {ι A : Type} [Fintype A]

def Safe (S : Set (Tree ι A)) (j : ℕ) : Set (Tree ι A) :=
  {t | ∀ p : List ι, p.length < j → atPath t p ∈ S}

theorem infinite_viability [TopologicalSpace A] {S : Set (Tree ι A)}
    (hc : IsClosed S) (h : ∀ j, (Safe S j).Nonempty) :
    ∃ t, ∀ p, atPath t p ∈ S := by
  have hcl (j : ℕ) : IsClosed (Safe S j) := by
    simp only [Safe,Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => hc.preimage (continuous_atPath p)
  have hm (j : ℕ) : Safe S (j+1) ⊆ Safe S j :=
    fun _ ht p hp => ht p (Nat.lt_succ_of_lt hp)
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (Safe S) hm h (hcl 0).isCompact hcl
  exact ⟨t,fun p => Set.mem_iInter.mp ht (p.length+1) p (Nat.lt_succ_self _)⟩

end
end AHT.Common.Pairing.Tree
