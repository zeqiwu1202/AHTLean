import AHT.LowerBound.DenseLimit
import AHT.LowerBound.ThresholdProblem
import AHT.LowerBound.ReplacementMoment

/-! The lower bounds for one quantile design, including independent
replacement of outcomes and the reduction to binary tests. -/
noncomputable section
open Filter MeasureTheory
namespace AHT.LowerBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : ℕ} {B τ s w r α : ℝ}

structure DenseLevels (μ : Measure X) [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (τ w : ℝ) where
  D : ℕ
  D_pos : 0 < D
  x : ℝ
  wx : x ≤ w
  η₀ : ℝ
  c : ℝ
  cD : ℝ
  c_pos : 0 < c
  η_pos : 0 < η₀
  family : ∀ η, 0 < η → η ≤ η₀ →
    ∀ᶠ n in atTop, Nonempty (DenseAt μ C regular D τ x w η c cD n)

structure FiniteLevels (μ : Measure X) [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (τ s w : ℝ) where
  dense : DenseLevels μ C regular τ w
  D : ℕ
  D_pos : 0 < D
  a : ℝ
  cB : ℝ
  cD : ℝ
  a_pos : 0 < a
  a_small : a ≤ 1
  cB_pos : 0 < cB
  cD_pos : 0 < cD
  η : ℝ
  cT : ℝ
  cT_pos : 0 < cT
  η_pos : 0 < η
  η_small : η ≤ 1
  boundary : ∀ᶠ n in atTop, Nonempty (BoundaryAt μ C regular D τ s w a cB cD n)
  threshold : ∀ᶠ n in atTop, ∀ Q, Nonempty (ThresholdAt μ C regular D τ s η cT cD n Q)

variable {C : Classes (Candidates X B)}
    {old new : ProbabilityMeasure (Model.Obs d X) → Prop} (hτ : τ ∈ Set.Ioo (0:ℝ) 1)

theorem DenseLevels.original (L : DenseLevels μ C old τ w) (hw : 0 < w) (hα : α < 1) :
    ((design d X B hτ).problem C old).randomBound (denseRate w) α :=
  dense_limit C old hτ L.D_pos hw L.wx L.c_pos hα L.η_pos L.family

theorem FiniteLevels.original (L : FiniteLevels μ C old τ s w) (h : CaiLow)
    (hs : 0 ≤ s) (hw : 0 < w) (hα : α < 1) :
    ((design d X B hτ).problem C old).randomBound (lowerRate s w) α := by
  let M := (design d X B hτ).problem C old
  have hd := L.dense.original hτ hw hα
  have hb := boundary_limit C old hτ L.D_pos hw L.a_pos L.a_small L.cB_pos L.boundary
  have ht := threshold_limit C old hτ h L.D_pos hs L.cD_pos L.cT_pos L.η_pos L.η_small L.threshold
  have hn : ∀ n, 0 ≤ denseRate w n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h₁ := M.randomBound_max hn hd (M.randomBound_of_riskToOne hα hb)
  exact M.randomBound_max (fun n => (hn n).trans (le_max_left _ _)) h₁
    (M.randomBound_of_riskToOne hα ht)

variable (H : Replacement B τ r)

theorem dense_lower (L : DenseLevels μ C old τ w) (hw : 0 < w) (hα : α < 1)
    (closed : ∀ p : (H.model d X).admissible C old, new
      ⟨(H.channel d X).law (p.val : Measure _),inferInstance⟩) :
    ((H.model d X).problem C new).lowerBound (denseRate w) α :=
  Problem.lowerBound_of_randomBound _ ((H.transfer C old new closed).randomBound
    (L.original H.level hw hα))

theorem finite_lower (L : FiniteLevels μ C old τ s w) (h : CaiLow)
    (hs : 0 ≤ s) (hw : 0 < w) (hα : α < 1)
    (closed : ∀ p : (H.model d X).admissible C old, new
      ⟨(H.channel d X).law (p.val : Measure _),inferInstance⟩) :
    ((H.model d X).problem C new).lowerBound (lowerRate s w) α :=
  Problem.lowerBound_of_randomBound _ ((H.transfer C old new closed).randomBound
    (L.original H.level h hs hw hα))

end AHT.LowerBound
