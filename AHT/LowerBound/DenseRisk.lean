import AHT.LowerBound.DenseLaw

/-! Worst-case error sum for the dense experiment. -/
noncomputable section
open MeasureTheory Finset Real
namespace AHT.LowerBound.Dense
open BoundaryFamily

variable {d K J n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {P : Model d J μ} {F : BoundaryFamily P}
    {C : Classes P.Functions} {regular : ProbabilityMeasure (Model.Obs d X) → Prop}
    {cD : ℝ}

/-- Regional values and admissibility of the constructed functions. -/
structure Choices (F : BoundaryFamily P) (C : Classes P.Functions)
    (regular : ProbabilityMeasure (Model.Obs d X) → Prop) (cD : ℝ) (K : ℕ) where
  e : Fin K × Bool ≃ Fin J
  g : P.Functions
  h : (Fin K → Bool) → P.Functions
  offset : F.Δ = 1
  null_trace : F.Trace 0 0 g.val
  alt_trace : ∀ θ, F.Trace (paired e θ) 1 (h θ).val
  restricted : g ∈ C.restricted
  full : ∀ θ, h θ ∈ C.full
  law₀ : regular ⟨P.obsLaw g,inferInstance⟩
  law₁ : ∀ θ, regular ⟨P.obsLaw (h θ),inferInstance⟩
  positive : 0 ≤ cD
  geometry : ∀ φ ∈ C.restricted, cD * F.δ ≤ P.V *
    ∫ x in P.A.geo, |φ.val x - P.h₀ x - P.t x| ∂μ

variable (B : Choices F C regular cD K) (T : Test (Fin n → Model.Obs d X))

theorem alternative (θ : Fin K → Bool) :
    F.separationRate cD ≤ C.separation (P.core.moment (P.obsLaw (B.h θ))) := by
  obtain ⟨S,hS,hz⟩ := inactive B.e θ
  have hs : (J:ℝ)/4 ≤ S.card := by
    rw [hS]
    have he : (K:ℝ)*2 = J := by exact_mod_cast paired_count B.e
    linarith [Nat.cast_nonneg (α := ℝ) K]
  apply F.separated (B.alt_trace θ) C B.positive _ S hs
  · rw [B.offset]
    exact hz
  rw [B.offset,mul_one]
  exact B.geometry

theorem mean_power :
    1 - (∑ θ, mass θ * T.mean (Measure.pi (fun _ => P.obsLaw (B.h θ)))) ≤
      (P.core.problem C regular).miss T (F.separationRate cD) := by
  let M := P.core.problem C regular
  have h (θ : Fin K → Bool) :
      1 - T.mean (Measure.pi (fun _ => P.obsLaw (B.h θ))) ≤ M.miss T (F.separationRate cD) :=
    M.le_miss T (p := admissibleLaw C regular (B.h θ) (B.full θ) (B.law₁ θ))
      (alternative B θ)
  have hi := sum_le_sum (s := univ) (fun θ _ => mul_le_mul_of_nonneg_left (h θ) (mass_nonneg θ))
  simpa only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, mass_sum, one_mul] using hi

include B in
theorem finite_risk_tail {b : ℝ} (hb : 0 < b)
    (he : exp ((tailConstant P)^2 * ((n:ℝ)^2 * (P.ν * F.δ)^4 / J)) ≤ 1 + b^2) :
    1 - b/2 ≤ (P.core.problem C regular).risk T (F.separationRate cD) := by
  let E := experiment B.e B.h B.null_trace B.alt_trace
  have hE : exp ((n:ℝ)^2/2 * ∑ k, E.v k^2) ≤ 1+b^2 :=
    (exp_le_exp.mpr (experiment_exponent_bound B.e B.null_trace B.h B.alt_trace n)).trans he
  have ht := E.test_bound (R := fun θ => P.obsLaw (B.h θ))
    (fun θ => dense_reweight B.null_trace (B.alt_trace θ)) T hb hE
  have hn : T.mean (Measure.pi (fun _ => P.obsLaw B.g)) ≤ (P.core.problem C regular).size T :=
    (P.core.problem C regular).le_size T
      (p := admissibleLaw C regular B.g (C.subset B.restricted) B.law₀) (P.null C B.restricted)
  unfold Problem.risk
  linarith [(abs_le.mp ht).2, mean_power B T]

include B in
theorem randomized_bound_tail {b : ℝ} (hb : 0 < b)
    (he : exp ((tailConstant P)^2 * ((n:ℝ)^2 * (P.ν * F.δ)^4 / J)) ≤ 1 + b^2) {r : ℝ}
    (hr : r ≤ F.separationRate cD) :
    1 - b/2 ≤ (P.core.problem C regular).randomized n r :=
  le_ciInf fun S => (finite_risk_tail B S hb he).trans
    ((P.core.problem C regular).risk_antitone _ hr)

include B in
theorem finite_risk {b : ℝ} (hb : 0 < b)
    (he : exp ((n:ℝ)^2 * (P.ν * F.δ)^4 / J) ≤ 1 + b^2) :
    1 - b/2 ≤ (P.core.problem C regular).risk T (F.separationRate cD) := by
  refine finite_risk_tail B T hb ((exp_le_exp.mpr ?_).trans he)
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (tailConstant_pos P).le (by linarith [tailConstant_le P]))

include B in
theorem randomized_bound {b : ℝ} (hb : 0 < b)
    (he : exp ((n:ℝ)^2 * (P.ν * F.δ)^4 / J) ≤ 1 + b^2) {r : ℝ}
    (hr : r ≤ F.separationRate cD) :
    1 - b/2 ≤ (P.core.problem C regular).randomized n r :=
  le_ciInf fun S => (finite_risk B S hb he).trans
    ((P.core.problem C regular).risk_antitone _ hr)

end AHT.LowerBound.Dense
