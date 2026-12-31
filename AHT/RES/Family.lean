import AHT.RES.Budget

/-! One family of population and sample sieves across all dimensions.
The slot types are concrete Euclidean spaces. -/
noncomputable section
open Filter Real MeasureTheory AHT.Covariance AHT.Spectral
namespace AHT.RES

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {P Z : Type*} [MeasurableSpace Z] {S : Scan P} {μ : P → Measure Z}

structure Family (S : Scan P) (μ : P → Measure Z) where
  D : ℝ
  pos : 0 < D
  retained : ℕ → ℕ
  nonempty : ∀ j, 0 < j → 0 < retained j
  dict : ∀ n p i, Dictionaries (μ p) (Space (S.J n i)) (Space (S.k n i))
    (Space (retained (S.J n i))) D (S.J n i)
  pop : ∀ n p i, Population (dict n p i) S.c
  sample : ∀ n p i (z : Fin n → Z), EmpiricalPair (dict n p i) (pop n p i) z
  singular : ∀ n p i, S.σ p (S.J n i) =
    minStretch (cross (μ p) (dict n p i).X (dict n p i).Y)

namespace Family
variable (G : Family S μ)

def TroppInput : Prop :=
  ∀ n i, Tropp Z (Space (S.J n i)) (Space (S.k n i)) (Space (G.retained (S.J n i)))

def primitive (n : ℕ) (p : P) (i : ℕ) : Set (Fin n → Z) := {z | (G.dict n p i).Good z}

def observed (n : ℕ) (p : P) (z : Fin n → Z) (i : ℕ) := minStretch (G.sample n p i z).T

def alignmentConstant := (8 + 8 * stabilityConstant S.c) * S.inflation G.D

theorem constant_pos : 0 < G.alignmentConstant := by
  have := stabilityConstant_pos S.hc
  have := S.inflation_pos G.pos
  unfold alignmentConstant
  positivity

variable [∀ p, IsProbabilityMeasure (μ p)]

theorem primitive_uniform (ht : G.TroppInput) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real
      {z | ∀ i ≤ S.plus n p, z ∈ G.primitive n p i}ᶜ ≤ ε := by
  refine S.grid_failure G.primitive (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) G.pos.le) ?_ he
  filter_upwards [S.small G.pos, eventually_gt_atTop 0,
    (start_top S.hd S.e).eventually (eventually_gt_atTop 1)] with n hs hn hb
  intro p i hi
  have hj := hb.trans_le (Nat.cast_le.mpr (S.Jmin n i))
  exact (G.dict n p i).failure (ht n i) hn hj G.pos (hs p i hi).gram

theorem fixed_pair {n i : ℕ} {p : P} {z : Fin n → Z}
    (hs : S.Small G.D n i) (hz : z ∈ G.primitive n p i) :
    |G.observed n p z i - S.σ p (S.J n i)| ≤ 10 * factor G.D * S.noise n i ∧
    (G.sample n p i z).Aligned (G.alignmentConstant * S.amplified n i) := by
  letI : NeZero (S.J n i) := ⟨(S.Jpos ..).ne'⟩
  letI : NeZero (G.retained (S.J n i)) := ⟨(G.nonempty _ (S.Jpos ..)).ne'⟩
  have hp := S.σpos n p i
  have hrel := S.relative_budget G.pos n i p
  rw [G.singular] at hp hrel ⊢
  rw [alignmentConstant, mul_assoc 10, mul_assoc (8+_)]
  exact (G.sample n p i z).simultaneous S.hc hp hz (S.dominates G.pos ..)
    hrel hs.singular hs.retained hs.projector

end Family
end AHT.RES
