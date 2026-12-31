import AHT.Common.Pairing.Regular
import AHT.Common.Walsh.Restriction

/-! Data needed for one global pair of sieve dimensions. Both transport
directions use the same tree, the same two scales and the same constant. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open AHT.Common.Pairing.Tree AHT.Common.Kernel
open scoped RealInnerProductSpace
namespace AHT.Common.Support

open BRS
variable {ι : Type} {d w κ θ u v : ℕ}
    (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)
    (g : ι ≃ (Fin w → Fin (2^v))) (hv : 1 < 2^v)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

structure Blocks (O : Order κ d) (P : Order θ w) (t : PermTree ι)
    (b c : ℝ) (n l s : ℕ) : Prop where
  left_pos : 0 < O.cutoff n
  right_pos : 0 < P.cutoff (10*n)
  left_free : Walsh.Fits κ (u*s) (free κ d (u*l) (O.cutoff n))
  right_test : Walsh.Fits θ (v*s) (BRS.test θ w (v*l) (P.cutoff (10*n)-1))
  left_test : Walsh.Fits κ (u*s) (BRS.test κ d (u*l) (O.cutoff n-1))
  right_free : Walsh.Fits θ (v*s) (free θ w (v*l) (P.cutoff (retained n)))
  forward : ∀ p : List ι, ∀ a ∈ ({1,c} : Set ℝ),
    Walsh.RegularLeft e hu g hv κ θ s (atPath t p) b a
      (free κ d (u*l) (O.cutoff n)) (BRS.test θ w (v*l) (P.cutoff (10*n)-1))
  backward : ∀ p : List ι, ∀ a ∈ ({1,c} : Set ℝ),
    Walsh.RegularRight e hu g hv κ θ s (atPath t p) b a
      (BRS.test κ d (u*l) (O.cutoff n-1)) (free θ w (v*l) (P.cutoff (retained n)))

end AHT.Common.Support
