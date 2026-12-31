import AHT.Raw.System

/-! The direct test uses the same observed singular values and the
first J instruments. Its Gram is the leading block of the full matrix
used in Step 1. -/

noncomputable section
open MeasureTheory
namespace AHT.Guided.Direct
open Covariance Power.MatrixOps Raw Spectral RES ContinuousLinearMap

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : Raw.System S X W}

def factor (U : Raw.System S X W) (D : Design I X W Z) (n i : ℕ) (z : Fin n → Z) :=
  Raw.rootOf (Raw.empirical_pos (U.b (S.J n i) ∘ D.w) z)

def slot (U : Raw.System S X W) (D : Design I X W Z) (n i : ℕ) :
    Bases Z (Space (S.J n i)) (Space (S.k n i)) (Space (S.J n i)) where
  X := (U.slot D n i).X
  Y := (U.slot D n i).Y
  ι := includeFirst (S.more n i).le
  mx := (U.slot D n i).mx
  my := (U.slot D n i).my

theorem first_eq (U : Raw.System S X W) (D : Design I X W Z) (n i : ℕ) (w : W) :
    analysisMap (slot U D n i).ι (U.b (S.k n i) w) = U.b (S.J n i) w := by
  apply PiLp.ext
  intro j
  exact (prefix_apply _ _ _).trans (U.nested _ _ _ w j)

def rule (U : Raw.System S X W) (D : Design I X W Z)
    (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) : NPQIV.Rule S D where
  singular n z i := (U.slot D n i).singular z
  instrument n i z w := ((slot U D n i).rA z).N (U.b (S.J n i) w)
  fit := fit

variable (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I)

theorem instrument_eq {n : ℕ} (i : ℕ) (z : Fin n → Z) (w : W) :
    (rule U D fit).instrument n i z w =
      analysisMap ((slot U D n i).B z) (((U.slot D n i).kA z).N (U.b (S.k n i) w)) := by
  let d := slot U D n i
  change (d.rA z).N (U.b (S.J n i) w) =
    adjoint (Root.columns d.ι (d.kA z) (d.rA z)) ((d.kA z).N (U.b (S.k n i) w))
  rw [Root.recover _ _ _ (Ridge.regular _ (empirical_pos d.Y z)), first_eq]

theorem instrument_regular {n : ℕ} (i : ℕ) (z : Fin n → Z) (w : W)
    (hk : Function.Injective (empirical (U.slot D n i).Y (U.slot D n i).Y z)) :
    (rule U D fit).instrument n i z w = (factor U D n i z).N (U.b (S.J n i) w) := by
  let d := slot U D n i
  have he : block d.ι (Ridge.adjust (empirical d.Y d.Y z)) =
      empirical (U.b (S.J n i) ∘ D.w) (U.b (S.J n i) ∘ D.w) z := by
    change Function.Injective (empirical d.Y d.Y z) at hk
    rw [Ridge.unchanged _ hk, ← empirical_first]
    have hf : first d.ι d.Y = U.b (S.J n i) ∘ D.w := funext fun u => first_eq U D n i (D.w u)
    rw [hf]
  exact congrArg (fun M => Ring.inverse (root M) (U.b (S.J n i) w)) he

theorem measurable_singular (n i : ℕ) :
    Measurable fun z => (rule U D fit).singular n z i := (U.slot D n i).ms

theorem measurable_gram : (rule U D fit).GramMeasurable := by
  apply NPQIV.Rule.gram_of_measurable
  intro n i l
  let d := slot U D n i
  have hk := Ridge.measurable (measurable_empirical (n := n) d.my d.my)
  have hr : Measurable fun z : Fin n → Z =>
      block d.ι (Ridge.adjust (empirical d.Y d.Y z)) :=
    measurable_comp measurable_const (measurable_comp hk measurable_const)
  exact measurable_apply (measurable_inverse_root hr)
    (((U.mb _).comp D.w_meas).comp (measurable_pi_apply l))

end AHT.Guided.Direct
