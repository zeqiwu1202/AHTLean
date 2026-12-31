import AHT.Raw.Adjustment

/-! All observable matrices are defined before a population law is specified.
Use the Step 1 correction for the observable rule. Keep the original Gram
factors for the concentration event in Lemma B.4(i). -/
noncomputable section
open MeasureTheory ContinuousLinearMap InnerProductSpace
open AHT.Power.MatrixOps AHT.Spectral AHT.Covariance
namespace AHT.Raw
variable {Z E F R : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] {n : ℕ}

structure Bases (Z E F R : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R] where
  X : Z → E
  Y : Z → F
  ι : R →ₗᵢ[ℝ] F
  mx : StronglyMeasurable X
  my : StronglyMeasurable Y

namespace Bases
variable (d : Bases Z E F R) (z : Fin n → Z)

def W := first d.ι d.Y

omit [FiniteDimensional ℝ E] in
theorem mw : StronglyMeasurable d.W := (analysisMap d.ι).continuous.comp_stronglyMeasurable d.my

def x := rootOf (empirical_pos d.X z)
def k := rootOf (empirical_pos d.Y z)
def r := rootOf (empirical_pos d.W z)
/-- The adjusted factors used in the statistic and the empirical scan. -/
def xA := rootOf (Ridge.positive _ (empirical_pos d.X z))
def kA := rootOf (Ridge.positive _ (empirical_pos d.Y z))
def rA := rootOf (block_positive d.ι (d.kA z))
def T := (d.kA z).N.comp ((empirical d.X d.Y z).comp (d.xA z).N)
def singular := minStretch (d.T z)

/-- The retained Gram is the leading block of the same full Gram, even
when the retained sample alone would have full rank. -/
def B : R →ₗᵢ[ℝ] F :=
  (d.kA z).frame d.ι (d.rA z) rfl
    (block_regular _ (d.kA z) (Ridge.regular _ (empirical_pos d.Y z)))

omit [FiniteDimensional ℝ E] in
theorem B_formula :
    synth (d.B z) = Root.columns d.ι (d.kA z) (d.rA z) := rfl

omit [FiniteDimensional ℝ E] in
theorem B_orthogonal :
    (adjoint (synth (d.B z))).comp (synth (d.B z)) = 1 := (d.B z).adjoint_comp_self

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] in
theorem xN_eq (hx : Function.Injective (empirical d.X d.X z)) :
    (d.xA z).N = (d.x z).N :=
  congrArg (fun M => Ring.inverse (root M)) (Ridge.unchanged _ hx)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
theorem kN_eq (hk : Function.Injective (empirical d.Y d.Y z)) :
    (d.kA z).N = (d.k z).N :=
  congrArg (fun M => Ring.inverse (root M)) (Ridge.unchanged _ hk)

omit [FiniteDimensional ℝ E] in
theorem B_eq (hk : Function.Injective (empirical d.Y d.Y z)) :
    synth (d.B z) = Root.columns d.ι (d.k z) (d.r z) := by
  have he : block d.ι (Ridge.adjust (empirical d.Y d.Y z)) = empirical d.W d.W z := by
    rw [Ridge.unchanged _ hk,W,empirical_first]
  have hP : (d.kA z).P = (d.k z).P := congrArg root (Ridge.unchanged _ hk)
  have hN : (d.rA z).N = (d.r z).N := congrArg (fun M => Ring.inverse (root M)) he
  rw [B_formula,Root.columns,hP,hN]
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] in
theorem mxN : Measurable (fun z : Fin n → Z => (d.xA z).N) :=
  measurable_inverse_root (Ridge.measurable (measurable_empirical d.mx d.mx))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
theorem mkN : Measurable (fun z : Fin n → Z => (d.kA z).N) :=
  measurable_inverse_root (Ridge.measurable (measurable_empirical d.my d.my))

omit [FiniteDimensional ℝ R] in
theorem mT : Measurable (d.T (n := n)) :=
  measurable_comp d.mkN (measurable_comp (measurable_empirical d.mx d.my) d.mxN)

omit [FiniteDimensional ℝ R] in
theorem ms : Measurable (d.singular (n := n)) := measurable_minStretch d.mT

omit [FiniteDimensional ℝ E] in
theorem mB : Measurable fun z : Fin n → Z => synth (d.B z) := by
  have hk := Ridge.measurable (measurable_empirical (n := n) d.my d.my)
  have hr : Measurable fun z : Fin n → Z =>
      block d.ι (Ridge.adjust (empirical d.Y d.Y z)) :=
    measurable_comp measurable_const (measurable_comp hk measurable_const)
  exact measurable_comp (measurable_root hk)
    (measurable_comp measurable_const (measurable_inverse_root hr))

structure Choice (d : Bases Z E F R) (n : ℕ) where
  V : (Fin n → Z) → E →ₗᵢ[ℝ] F
  A : (Fin n → Z) → E →ₗᵢ[ℝ] F
  spans : ∀ z, Set.range (d.T z) ⊆ Set.range (V z)
  selected : ∀ z, Selected (V z) (d.B z) (A z)
  meas : Measurable (fun z => synth (A z))

namespace Choice
variable {d} (q : d.Choice n)
def loadings (z : Fin n → Z) := (analysisMap (q.A z)).comp (d.kA z).N

theorem measurable : Measurable q.loadings :=
  measurable_comp (measurable_adjoint q.meas) d.mkN

end Choice
end Bases
end AHT.Raw
