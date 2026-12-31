import AHT.Size.FamilyArray

/-! # Retained approximation for the frame selected in the RES family -/

open MeasureTheory Real Filter ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

def dictionary (n : ℕ) (p : ι) (i : ℕ) :
    Power.Dictionary D (μ p) (S.k n i) √(G.D * S.J n i) where
  b := U.z n p i
  meas := (U.meas n p i).stronglyMeasurable
  bound := by
    intro w
    exact (le_sqrt_of_sq_le (U.bound n p i w)).trans
      (le_mul_of_one_le_right (sqrt_nonneg _) (Real.one_le_sqrt.mpr
        (by exact_mod_cast (S.Jpos n i).trans (S.more n i))))
  gram := by
    intro u v
    have hh := U.white n p i (EuclideanSpace.single u 1) (EuclideanSpace.single v 1)
    simpa [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm] using hh

def retained (n : ℕ) (p : ι) (i : ℕ) :=
  LinearMap.range ((U.dictionary n p i).synthesis.comp (G.pop n p i).B.toLinearMap)

instance retained_projection (n : ℕ) (p : ι) (i : ℕ) :
    (U.retained n p i).HasOrthogonalProjection := by
  unfold retained
  infer_instance

omit [∀ p, IsProbabilityMeasure (μ p)] in
theorem keeps (G : RES.Family S μ) (n : ℕ) (p : ι) (i : ℕ)
    (x : Coords (G.retained (S.J n i))) :
    adjoint (analysisMap (G.pop n p i).A)
      (analysisMap (G.pop n p i).A ((G.pop n p i).B x)) = (G.pop n p i).B x := by
  let y := G.pop n p i
  obtain ⟨v,hv⟩ := y.retains S.hc (Set.mem_range_self x)
  change adjoint (analysisMap y.A) (analysisMap y.A (y.B x)) = y.B x
  rw [← hv, analysis_synth, analysisMap, adjoint_adjoint]
  rfl

/-- Only the retained dictionary enters the primitive approximation
condition. Inclusion in the augmented dictionary follows from selection. -/
def Smooth (T : ℕ → ℕ → Set H) : Prop :=
  ∃ b c E w : ℝ, 0 < b ∧ 0 < c ∧ 0 ≤ E ∧ 1/2 < w ∧
    ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p,
      b * (S.J n i : ℝ) ≤ G.retained (S.J n i) ∧
      ∀ h ∈ T n i, c * ‖D.moment (μ p) h‖ - E * (G.retained (S.J n i) : ℝ)^(-w) ≤
        ‖(U.retained n p i).starProjection (D.moment (μ p) h)‖

theorem bridge {C : ℝ} (ha : U.Approximation C) {T : ℕ → ℕ → Set H} (hs : U.Smooth T)
    (m : ℕ) (p : ℕ → ι) : Scan.Bridge S m p (U.point m p) T := by
  obtain ⟨b,c,E,w,hb,hc,he,hw,h⟩ := hs
  refine ⟨c,E*b^(-w),w,hc,by positivity,hw,?_⟩
  filter_upwards [h, U.valid ha m p] with n hn hv
  intro i hi
  obtain ⟨hl,hr⟩ := hn (p n) i (Grid.mem_slots.mp hi)
  refine (hv i hi).bridge hb he (by linarith) ?_
  refine ⟨(S.Jpos n i).trans (S.more n i), G.retained (S.J n i),
    (G.pop n (p n) i).B.toLinearMap, ?_, keeps G n (p n) i, ?_⟩
  · rw [Scan.rank]
    exact hl
  · exact hr

end AHT.Size.NullData
