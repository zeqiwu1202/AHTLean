import AHT.Raw.Select

/-! Building the population data from the paper's positive Gram matrices,
uniform envelopes and the two singular value assumptions. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
open AHT.Power.MatrixOps Module
variable {U : System S X W}

structure Positive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Z) (x : Z → E) : Prop where
  pos : (cross μ x x).IsPositive
  regular : Function.Injective (cross μ x x)

def Positive.standard {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : Measure Z} {x : Z → E} (h : Positive μ x) :
    Standard μ x := ⟨rootOf h.pos,h.regular⟩

structure Grams (U : System S X W) (D : Design I X W Z) (law : P → ProbabilityMeasure Z) : Prop where
  x : ∀ n p i, Positive (law p) (U.slot D n i).X
  k : ∀ n p i, Positive (law p) (U.slot D n i).Y

namespace Grams
variable (g : Grams U D law)

def moment (n : ℕ) (p : P) (i : ℕ) :=
  cross (law p) (g.x n p i).standard.white (g.k n p i).standard.white

def V (n : ℕ) (p : P) (i : ℕ) := completion (System.dim S n i) (g.moment n p i)
def B (n : ℕ) (p : P) (i : ℕ) := (g.k n p i).standard.kept (U.slot D n i).ι
def A (n : ℕ) (p : P) (i : ℕ) :=
  withPrefix (includeFirst (U.le n i).le) (g.V n p i) (g.B n p i)

theorem maximal (n : ℕ) (p : P) (i : ℕ) (A' : Space (S.J n i) →ₗᵢ[ℝ] Space (S.k n i)) :
    criterion (g.V n p i) (g.B n p i) A' ≤
    criterion (g.V n p i) (g.B n p i) (g.A n p i) :=
  (withPrefix_selected _ _ _).maximal _

end Grams

structure Geometry (g : Grams U D law) where
  M : ℝ
  nonneg : 0 ≤ M
  structural : ∀ n p i x, ‖(g.x n p i).standard.N (U.ψ (S.J n i) x)‖^2 ≤ M*S.J n i
  instrument : ∀ n p i w, ‖(g.k n p i).standard.N (U.b (S.k n i) w)‖^2 ≤ M*S.k n i
  singular : ∀ n p i, S.σ p (S.J n i) = minStretch (g.moment n p i)
  guided : ∀ n p i, S.c ≤ minStretch ((analysisMap (g.V n p i)).comp (synth (g.B n p i)))

namespace Geometry
variable {g : Grams U D law} (h : Geometry g)

def L := max (max (2*S.D) 2) (max h.M (h.M*S.D))
theorem pos : 0 < h.L := lt_of_lt_of_le (by norm_num : (0:ℝ)<2)
  ((le_max_right ..).trans (le_max_left ..))

theorem bound (n : ℕ) (p : P) (i : ℕ) (w : W) :
    ‖(g.k n p i).standard.N (U.b (S.k n i) w)‖^2 ≤ h.L * S.J n i := by
  refine (h.instrument n p i w).trans ?_
  calc
    _ ≤ h.M * (S.D * S.J n i) := mul_le_mul_of_nonneg_left (S.size _ (S.Jpos ..)) h.nonneg
    _ ≤ h.L * S.J n i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans (le_max_right ..)) (Nat.cast_nonneg _)

theorem rank (n i : ℕ) : (S.k n i : ℝ) ≤ h.L * S.J n i / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  calc
    _ ≤ 2 * (S.D * S.J n i) := mul_le_mul_of_nonneg_left (S.size _ (S.Jpos ..)) (by norm_num)
    _ ≤ h.L * S.J n i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans (le_max_left ..)) (Nat.cast_nonneg _)

def pair (n : ℕ) (p : P) (i : ℕ) : Pair (U.slot D n i) (law p) h.L (S.J n i) S.c where
  x := (g.x n p i).standard
  k := (g.k n p i).standard
  bx z := (h.structural n p i (D.x z)).trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) (Nat.cast_nonneg _))
  byk z := h.bound n p i (D.w z)
  ex := by
    rw [finrank_euclideanSpace_fin]
    exact (Nat.cast_le.mpr (S.more n i).le).trans (h.rank n i)
  ey := by rw [finrank_euclideanSpace_fin]; exact h.rank n i
  V := g.V n p i
  A := g.A n p i
  spans := completion_spans _ _
  guided := h.guided n p i
  chosen := withPrefix_selected _ _ _

def data : PopulationData U D law where
  L := h.L
  pos := h.pos
  pair := h.pair
  envelope := h.bound
  singular := h.singular

end Geometry
end AHT.Raw
