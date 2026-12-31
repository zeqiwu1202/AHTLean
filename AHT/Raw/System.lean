import AHT.Raw.Pair
import AHT.Power.MeasurableFitRule

/-! Original structural dictionary, instrument dictionary, and numerical prefix
operator on the deterministic scan. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}

section
variable {r k : ℕ} (h : r ≤ k)
def includeFirst (h : r ≤ k) : Space r →ₗᵢ[ℝ] Space k where
  toFun x := ∑ i, x i • EuclideanSpace.single (Fin.castLE h i) 1
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]
  norm_map' x := by
    let v := (EuclideanSpace.basisFun (Fin k) ℝ) ∘ (Fin.castLEEmb h)
    have hv : Orthonormal ℝ v :=
      (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.comp _ (Fin.castLEEmb h).injective
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq]
    have he := hv.inner_sum (fun i => x i) (fun i => x i) Finset.univ
    simpa [v,EuclideanSpace.basisFun_apply,Fin.castLEEmb,sq] using he

theorem prefix_apply (x : Space k) (i : Fin r) :
    analysisMap (includeFirst h) x i = x (Fin.castLE h i) := by
  have he : synth (includeFirst h) (EuclideanSpace.single i 1) =
      EuclideanSpace.single (Fin.castLE h i) 1 := by
    change ∑ j, (EuclideanSpace.single i (1:ℝ) : Space r) j •
      (EuclideanSpace.single (Fin.castLE h j) 1 : Space k) = _
    simp [EuclideanSpace.single,PiLp.single_apply,ite_smul]
  simpa only [analysisMap,he,EuclideanSpace.inner_single_left,map_one,one_mul] using
    adjoint_inner_right (synth (includeFirst h)) (EuclideanSpace.single i 1) x
end

structure System (S : Scan P) (X W : Type) [MeasurableSpace X] [MeasurableSpace W] where
  ψ : ∀ j, X → Space j
  b : ∀ k, W → Space k
  mψ : ∀ j, Measurable (ψ j)
  mb : ∀ k, Measurable (b k)
  nested : ∀ r k (h : r ≤ k) w (i : Fin r), b k w (Fin.castLE h i) = b r w i
  r : ℕ → ℕ
  pos : ∀ j, 0 < j → 0 < r j
  le : ∀ n i, r (S.J n i) < S.J n i

namespace System
variable (U : System S X W)

def slot (D : Design I X W Z) (n i : ℕ) :
    Bases Z (Space (S.J n i)) (Space (S.k n i)) (Space (U.r (S.J n i))) where
  X := U.ψ (S.J n i) ∘ D.x
  Y := U.b (S.k n i) ∘ D.w
  ι := includeFirst ((U.le n i).trans (S.more n i)).le
  mx := ((U.mψ _).comp D.x_meas).stronglyMeasurable
  my := ((U.mb _).comp D.w_meas).stronglyMeasurable

theorem first_eq (D : Design I X W Z) (n i : ℕ) (w : W) :
    analysisMap (U.slot D n i).ι (U.b (S.k n i) w) = U.b (U.r (S.J n i)) w := by
  apply PiLp.ext
  intro j
  exact (prefix_apply _ _ _).trans (U.nested _ _ _ w j)

abbrev Selection (D : Design I X W Z) := ∀ n i, (U.slot D n i).Choice n
variable {U} (Q : U.Selection D) (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I)

def rule (U : System S X W) (Q : U.Selection D) (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) :
    Rule S D where
  singular n z i := (U.slot D n i).singular z
  instrument n i z w := (Q n i).loadings z (U.b (S.k n i) w)
  fit := fit

theorem measurable_singular (n i : ℕ) :
    Measurable fun z => (U.rule Q fit).singular n z i := (U.slot D n i).ms

theorem measurable_gram : (U.rule Q fit).GramMeasurable := by
  apply Rule.gram_of_measurable
  intro n i l
  exact Power.MatrixOps.measurable_apply (Q n i).measurable
    (((U.mb _).comp D.w_meas).comp (measurable_pi_apply l))

end System
end AHT.Raw
