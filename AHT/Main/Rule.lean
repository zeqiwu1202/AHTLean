import AHT.RES.Restrict
import AHT.RES.Critical
import AHT.Power.Transfer

/-! A single rule on the observation space. Neither the sample instruments
nor the observed singular values nor the fit is indexed by the true law. -/
noncomputable section
open MeasureTheory Filter Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace AHT
namespace NPQIV
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]

structure Rule (S : RES.Scan P) (D : Design I X W Z) where
  singular : ∀ n, (Fin n → Z) → ℕ → ℝ
  instrument : ∀ n i, (Fin n → Z) → W → RES.Space (S.J n i)
  fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I

variable {S : RES.Scan P} {D : Design I X W Z} (A : Rule S D) {n : ℕ}

namespace Rule

def scores (i : ℕ) (z : Fin n → Z) (h : I) (k : Fin n) :=
  D.score h (z k) • A.instrument n i z (D.w (z k))

def objective (i : ℕ) (z : Fin n → Z) (h : I) :=
  ‖(n : ℝ)⁻¹ • ∑ k, A.scores i z h k‖^2

def statistic (i : ℕ) (z : Fin n → Z) (h : I) :=
  Power.quadratic (A.scores i z h) / (n * Power.normalizer D.τ (S.J n i))

def rejection (α : ℝ) (n : ℕ) : Set (Fin n → Z) :=
  {z | ∃ i ∈ S.slots n (A.singular n z),
    S.critical α n i (A.singular n z) < A.statistic i z (A.fit n i z)}

def IsTest (α : ℝ) := ∀ n, MeasurableSet (A.rejection α n)

def test {α : ℝ} (hm : A.IsTest α) (n : ℕ) := Test.event (A.rejection α n) (hm n)

theorem binary {α : ℝ} (hm : A.IsTest α) (n : ℕ) : (A.test hm n).binary :=
  Test.event_binary _ _

theorem rejects {α : ℝ} (hm : A.IsTest α) (n : ℕ) :
    {z | (A.test hm n).reject z = 1} = A.rejection α n := by
  ext z
  by_cases hz : z ∈ A.rejection α n <;> simp [test, Test.event, hz]

theorem statistic_eq (i : ℕ) (z : Fin n → Z) (h : I) :
    A.statistic i z h =
      (∑ k, ∑ l ∈ Finset.univ.erase k, ⟪A.scores i z h k,A.scores i z h l⟫) / n /
      (D.τ*(1-D.τ)*√(S.J n i : ℝ)) := by
  rw [statistic,Power.quadratic,Power.off_sum,div_div]
  rfl

end Rule

variable {law : P → ProbabilityMeasure Z} {G : RES.Family S (fun p => (law p : Measure Z))}

/-- The population-whitened dictionary and the empirical coordinates of
the same statistic in each probability space. -/
structure Coordinates (G : RES.Family S (fun p => (law p : Measure Z))) where
  basis : ∀ n, P → ∀ i, W → RES.Space (S.k n i)
  measurable : ∀ n p i, Measurable (basis n p i)
  same : ∀ n p i, (G.dict n p i).Y = basis n p i ∘ D.w
  envelope : ∀ n p i w, ‖basis n p i w‖^2 ≤ G.D * S.J n i
  singular : ∀ n p z, A.singular n z = G.observed n p z
  convert : ∀ n p i z w,
    A.instrument n i z w = adjoint (G.sample n p i z).Λ (basis n p i w)

namespace Coordinates
variable {A} (R : Coordinates A G)

theorem scores_eq (p : P) (i : ℕ) (z : Fin n → Z) (h : I) (k : Fin n) :
    A.scores i z h k =
      adjoint (G.sample n p i z).Λ (Power.instrumentScore D (R.basis n p i) h (z k)) := by
  rw [Rule.scores, R.convert n p, Power.instrumentScore,map_smul]

theorem statistic_eq (p : P) (i : ℕ) (z : Fin n → Z) (h : I) :
    A.statistic i z h = Power.feasible D (R.basis n p i) (G.sample n p i z).Λ z h := by
  have he := funext (R.scores_eq p i z h)
  rw [Rule.statistic,he]
  rfl

end Coordinates
end NPQIV
end AHT
