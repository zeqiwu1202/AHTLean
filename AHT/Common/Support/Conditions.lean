import AHT.Common.Support.Scan
import AHT.Common.Support.Projection
import AHT.Raw.Test

/-! Population hypotheses of the raw procedure. Only the smoothness
threshold, class entropy, null sieve definition and pointwise
measurability come from the testing setup. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
open AHT.Common.BRS
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {X P : Type} [MeasurableSpace X] {μ : Measure X} {W : Set (Point d)}
    {D : Dictionary κ k (CubeL2 k)} {E : Dictionary θ d (CubeL2 d)}
    {v c M B τ f L N U C₁ C₂ : ℝ} {S : Iso μ (uniformCube k)} {F : Frame W}
    {law : P → ProbabilityMeasure (Model.Obs d X)}
    {K : Classes (Candidates X B)} {ht : τ ∈ Set.Ioo (0:ℝ) 1}
    {s : AHT.Smoothness} {H : ℕ → Set (Candidates X B)}

structure SieveData (d : ℕ) (ht : τ ∈ Set.Ioo (0:ℝ) 1) (K : Classes (Candidates X B))
    (H : ℕ → Set (Candidates X B)) (s : AHT.Smoothness) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  entropy : Regularization.BoundedEntropy (design d X B ht) K.restricted C s.q
  subset : ∀ j, 1 ≤ j → H j ⊆ K.restricted
  measurable : ∀ j, 1 ≤ j → Power.PointwiseMeasurable ((design d X B ht).score '' H j)

theorem retained_ratio (j : ℕ) : (1/20:ℝ) * j ≤ retained j := by
  have h : j ≤ 20 * retained j := by unfold retained; omega
  have h' : (j:ℝ) ≤ 20 * retained j := by exact_mod_cast h
  linarith

namespace SpectralClass
variable [MeasurableEq X] (A : SpectralClass D E S F.chart.toIso law v c M)
    (a : Tuning) (R : Representatives D N) (Y : Representatives E U)

def conditions (J : SieveData d ht K H s C₁) (hf : 0 < f) (hc : 0 ≤ C₂)
    (hv : 3/4 + v < s.w) (hw : 1/2 < s.w)
    (hF : ∀ p, (design d X B ht).ConditionalDensity (law p : Measure _) f)
    (hb : ∀ p, F.cubeBall hw K ht L (law p))
    (ha : CubeApprox E (order F.I.dimension hw) L C₂) :
    Raw.Conditions (A.geometry a R Y ht B).data K H s where
  B := f
  M := C₁
  b := 1/20
  c := 1/2
  C := C₂
  hB := hf
  hM := J.nonneg
  hb := by norm_num
  hc := by norm_num
  hC := hc
  hw := hv
  density := hF
  entropy := J.entropy
  subset := J.subset
  measurable := J.measurable
  retained _ _ := retained_ratio _
  approximation n p i _ hφ :=
    projected Y (A.marg p).w (hb p) ha ((A.system a R Y).pos _ ((A.scan a).Jpos n i))
      ((A.geometry a R Y ht B).data.square n p i) hφ

end SpectralClass
end AHT.Common.Support
