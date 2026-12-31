import AHT.Common.Walsh.Collection
import AHT.Common.Pairing.UniformLocal
import AHT.Common.Support.Blocks

/-! One permutation tree works on every node for both projection directions,
every sufficiently large sample sieve size and either form of averaging. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}
open AHT.Common.Support Tree
variable {θ w u v B : ℕ} {ι : Type}
    (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)
    (g : ι ≃ (Fin w → Fin (2^v))) (hv : 1 < 2^v)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]
    [Nontrivial ι] [DecidableEq ι] [NeZero d] [NeZero w] [NeZero κ] [NeZero θ]
    (O : BRS.Order κ d) (P : BRS.Order θ w)

theorem choose_blocks (hk : κ < 2^u) (hl : θ < 2^v)
    (hB : 1 < B) (hx : 2^(u*d) = B) (hw : 2^(v*w) = B) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ b > (0:ℝ), ∃ t : PermTree ι, ∃ M s : ℕ, ∀ n ≥ M,
      ∃ l, Blocks e hu g hv O P t b c n l s := by
  let C := collection O P hB hx hw
  letI := C.finite
  obtain ⟨b,hb,T,hT⟩ := uniform_local e hu g hv hk hl C.X C.W C.Y C.V hc
    C.source C.target C.dual C.instrument C.fitsX C.fitsW C.fitsY C.fitsV C.forward C.backward
  refine ⟨b,hb,T,C.M,C.s,fun n hn => ?_⟩
  obtain ⟨l,i,hx,hw,hy,hv'⟩ := C.all n hn
  have h := C.ten
  have ht := fun p a ha => hT p i a ha
  rw [hx,hw,hy,hv'] at ht
  unfold BRS.Order.localFree at hx hv'
  unfold BRS.Order.localTest at hw hy
  exact ⟨l,cutoff_positive O (by omega),cutoff_positive P (by omega),
    hx ▸ C.fitsX i,hw ▸ C.fitsW i,hy ▸ C.fitsY i,hv' ▸ C.fitsV i,
    fun p a ha => (ht p a ha).1, fun p a ha => (ht p a ha).2⟩

end AHT.Common.Pairing.Walsh
