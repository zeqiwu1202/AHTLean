import AHT.Power.VectorBudget
import AHT.RES.MatrixEvent

/-!
# The selected population frame of the RES family

The X and W dictionaries of the covariance construction and the score
design describe the same original observations. Population whitening
implies the componentwise Gram identity. The retained frame inclusion
follows from the lower stretch condition of the augmented construction.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks Spectral Covariance
open scoped RealInnerProductSpace

variable {P I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
  {H : Classes I} {j k r : ℕ} {C Λ C₁ c b₀ w B : ℝ}

theorem gram_of_white {b : W → Vec k} {Y : Z → Vec k} (hy : White μ Y C)
    (he : ∀ z, Y z = b (D.w z)) (i l : Fin k) :
    (∫ z, b (D.w z) i * b (D.w z) l ∂μ) = if i = l then 1 else 0 := by
  have h := hy.bilinear hy (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)
  rw [hy.gram,ContinuousLinearMap.one_apply,EuclideanSpace.inner_single_left] at h
  simpa [EuclideanSpace.inner_single_right,EuclideanSpace.single,PiLp.single_apply,he,eq_comm] using h.symm

theorem retained_of_selected {V A : Vec j →ₗᵢ[ℝ] Vec k} {R : Vec r →ₗᵢ[ℝ] Vec k}
    (h : Selected V R A) (hmin : 0 < minStretch ((analysisMap V).comp (synth R)))
    (x : Vec r) : A (analysisMap A (R x)) = R x := by
  have ha := h.exhaust (injective_of_pos _ (by rw [guided_min]; exact hmin))
  obtain ⟨v,hv⟩ := ha.retains x
  rw [← hv,analysis_synth]

/-- A genuine moment problem. The codomain varies with the law. -/
def experiment (D : Design I X W Z) (H : Classes I) (law : P → ProbabilityMeasure Z) :=
  Problem.ofMoments H (fun p => Lp ℝ 2 (law p : Measure Z)) law
    (fun p => D.moment (law p : Measure Z))

variable {law : P → ProbabilityMeasure Z} {R : RES.Scan P}
  {G : RES.Family R (fun p => (law p : Measure Z))} {i : ℕ → ℕ}

/-- The W-basis on the chosen slot, its global envelope and its relation
to the normalized dictionary of B.4. -/
structure BasisData (D : Design I X W Z) (G : RES.Family R (fun p => (law p : Measure Z)))
    (i : ℕ → ℕ) (C : ℝ) where
  b : ∀ n, P → W → Vec (R.k n (i n))
  meas : ∀ n p, StronglyMeasurable (b n p)
  bound : ∀ n p y, ‖b n p y‖ ≤ C * √(R.k n (i n))
  same : ∀ n p z, (G.dict n p (i n)).Y z = b n p (D.w z)

namespace BasisData

variable (T : BasisData D G i C)

def dictionary (n : ℕ) (p : P) :
    Dictionary D (law p : Measure Z) (R.k n (i n)) C where
  b := T.b n p
  meas := T.meas n p
  bound := T.bound n p
  gram := gram_of_white (G.dict n p (i n)).wy (T.same n p)

abbrev space (n : ℕ) (p : P) :=
  (T.dictionary n p).retained (G.pop n p (i n)).B.toLinearMap

def approximates (H : Classes I) (c C₁ w : ℝ) :=
  ∀ n p, ∀ f ∈ H.restricted, c * ‖D.moment (law p : Measure Z) f‖ -
    C₁ * (G.retained (R.J n (i n)) : ℝ) ^ (-w) ≤
      ‖(T.space n p).starProjection (D.moment (law p : Measure Z) f)‖

def geometry (hr : ∀ n, b₀ * R.J n (i n) ≤ G.retained (R.J n (i n)))
    (ha : T.approximates H c C₁ w) (n : ℕ) (p : P) :
    Geometry D (law p : Measure Z) H (R.J n (i n)) R.D C C₁ c b₀ w where
  k := R.k n (i n)
  r := G.retained (R.J n (i n))
  T := T.dictionary n p
  R := (G.pop n p (i n)).B.toLinearMap
  A := (G.pop n p (i n)).A
  dim := R.few n (i n)
  enough := hr n
  kept := by
    intro x
    obtain ⟨y,hy⟩ := (G.pop n p (i n)).retains R.hc (Set.mem_range_self x)
    change (G.pop n p (i n)).A (analysisMap (G.pop n p (i n)).A
      ((G.pop n p (i n)).B x)) = (G.pop n p (i n)).B x
    rw [← hy,analysis_synth]
  approximation := ha n p

end BasisData
end
end AHT.Power
