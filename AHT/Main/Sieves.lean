import AHT.Main.Rule
import AHT.Computation.RegularizedSize
import AHT.Power.FeasibleLower
import AHT.UpperBound.SelectedPair

/-! Common hypothesis class, deterministic sieve dimensions, and
approximation estimates used on both sides of the test. -/
noncomputable section
open MeasureTheory Filter Real
namespace AHT.NPQIV
open Size
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {G : RES.Family S (fun p => (law p : Measure Z))} {A : Rule S D}

namespace Coordinates
variable (R : Coordinates A G)

def dictionary (n : ℕ) (p : P) (i : ℕ) :
    Power.Dictionary D (law p : Measure Z) (S.k n i) √G.D where
  b := R.basis n p i
  meas := (R.measurable n p i).stronglyMeasurable
  bound := fun w => (le_sqrt_of_sq_le (R.envelope n p i w)).trans (by
    rw [sqrt_mul G.pos.le]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (S.more n i).le))
      (sqrt_nonneg _))
  gram := Power.gram_of_white (G.dict n p i).wy (congrFun (R.same n p i))

def selected (s : Smoothness) : Power.BasisData D G (S.chosen s) √G.D where
  b n p := R.basis n p (S.chosen s n)
  meas n p := (R.dictionary n p _).meas
  bound n p := (R.dictionary n p _).bound
  same n p := congrFun (R.same n p _)

abbrev space (n : ℕ) (p : P) (i : ℕ) :=
  (R.dictionary n p i).retained (G.pop n p i).B.toLinearMap

end Coordinates

/-- These are the geometric, density and entropy assumptions of the
upper theorem. The final field is the first approximation inequality
applied at the retained dimension. -/
structure Sieves (R : Coordinates A G) (H : Classes I) (T : ℕ → Set I) (s : Smoothness) where
  B : ℝ
  M : ℝ
  b : ℝ
  c : ℝ
  C : ℝ
  hB : 0 < B
  hM : 0 ≤ M
  hb : 0 < b
  hc : 0 < c
  hC : 0 ≤ C
  hw : 3/4 + S.a < s.w
  F : ∀ p, D.ConditionalDensity (law p : Measure Z) B
  entropy : Regularization.BoundedEntropy D H.restricted M s.q
  subset : ∀ k, 1 ≤ k → T k ⊆ H.restricted
  measurable : ∀ k, 1 ≤ k → Power.PointwiseMeasurable (D.score '' T k)
  retained : ∀ n i, b * S.J n i ≤ G.retained (S.J n i)
  approximation : ∀ n p i, ∀ f ∈ H.restricted,
    c * ‖D.moment (law p : Measure Z) f‖ - C * (G.retained (S.J n i) : ℝ)^(-s.w) ≤
      ‖(R.space n p i).starProjection (D.moment (law p : Measure Z) f)‖

variable {R : Coordinates A G} {H : Classes I} {T : ℕ → Set I} {s : Smoothness}

def restricted (S : RES.Scan P) (T : ℕ → Set I) (n i : ℕ) : Set I :=
  T (Comparator.dimension S n i)

theorem index_pos (S : RES.Scan P) (n i : ℕ) : 1 ≤ Comparator.dimension S n i :=
  (S.Jpos n i).trans_le (le_max_left _ _)

namespace Sieves

def powerModel (h : Sieves R H T s) : Power.Model D H G s √G.D h.C h.c h.b h.B where
  hw := h.hw
  hC := sqrt_nonneg _
  h₁ := h.hC
  hc := h.hc
  hb := h.hb
  hB := h.hB.le
  F := h.F
  S n _ := restricted S T n (S.chosen s n)
  hs := Eventually.of_forall fun _ _ =>
    ⟨h.subset _ (index_pos ..), h.measurable _ (index_pos ..)⟩
  T := R.selected s
  enough n := h.retained n _
  approx n p := h.approximation n p _
  entropy := ⟨_,h.hM,h.entropy.entropy⟩

end Sieves
end AHT.NPQIV
