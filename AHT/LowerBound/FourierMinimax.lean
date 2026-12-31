import AHT.LowerBound.FourierPrimitives

/-! Theorem 3.1 for the Fourier Sobolev restriction norm on both domains.
Both rates use the same structural ball, null subset, and two prescribed
bounds for the class of data laws. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.FourierSpace
open Bump

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u w s α τ M f : ℝ}

theorem order {k : ℕ} (hk : 0 < k) (hu : 1/2 < u) : (k:ℝ) < 2*(k*u) := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  nlinarith

structure Instruments (W : Set (Point d)) : Prop where
  dimension : 0 < d
  measurable : MeasurableSet W
  bounded : Bornology.IsBounded W
  inside : (interior W).Nonempty

namespace Instruments
variable (I : Instruments W) (hw : 1/2 < w)

include I in
theorem positive : 0 < volume.real W :=
  ENNReal.toReal_pos (((isOpen_interior.measure_pos volume I.inside).trans_le
    (measure_mono interior_subset)).ne') I.bounded.measure_lt_top.ne

abbrev realization := eval W id (order I.dimension hw)

theorem domain : InstrumentDomain W (I.realization hw) w where
  dimension := I.dimension
  positive := I.positive
  measurable := I.measurable
  bounded := I.bounded
  inside := I.inside
  restriction g hg hc := by
    obtain ⟨e,he,ha⟩ := smooth W id (order I.dimension hw) I.dimension g hg hc
    refine ⟨e,he,eval_measurable W id _ I.measurable measurable_id _,?_⟩
    rw [ha]
    exact fun _ hx => Set.indicator_of_mem hx _

end Instruments

variable {D : StructuralDomain X}
    {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {H : Ball X (flatten m n) hp R}
    (Z : Primitives D H cD δ₀) (I : Instruments W)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (hu : 1/2 < u) (huw : u ≤ w)
    (hf : 0 < f) (hM : 0 < M) (hα : α < 1)
include Z hf hM hα

theorem general_dense :
    (canonicalProblem H.classes ht X W (I.realization (hu.trans_le huw)) f M).randomBound
      (denseRate w) α := by
  have hB := bound_pos hp (norm_nonneg Z.h |>.trans Z.interior.le)
  exact canonical_dense Z.data hB ht (I.domain (hu.trans_le huw))
    (smooth X (flatten m n) hp (Nat.add_pos_left D.dimension n))
    (by linarith) (by linarith) huw hf hM hα

omit hα in
theorem individual_bounds (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s) :
    Individual (canonicalProblem H.classes ht X W (I.realization (hu.trans_le huw)) f M) s w := by
  have hB := bound_pos hp (norm_nonneg Z.h |>.trans Z.interior.le)
  have hm : 0 < (m:ℝ) := by exact_mod_cast D.dimension
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg r).trans hr) hm
  exact canonical_finite Z.data hB ht (I.domain (hu.trans_le huw))
    (smooth X (flatten m n) hp (Nat.add_pos_left D.dimension n))
    (by linarith) (by linarith) huw hf hM (Z.localNull L) hs hr Z.margin


theorem minimax_infinite :
    (canonicalProblem H.classes ht X W (I.realization (hu.trans_le huw)) f M).lowerBound
      (denseRate w) α :=
  Problem.lowerBound_of_randomBound _ (general_dense Z I ht hu huw hf hM hα)

theorem minimax_finite (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s) (h : CaiLow) :
    (canonicalProblem H.classes ht X W (I.realization (hu.trans_le huw)) f M).lowerBound
      (lowerRate s w) α := by
  have he := individual_bounds Z I ht hu huw hf hM L hr
  exact Problem.finite_lower_reduction _ hα (he.dense α hα) he.boundary (he.threshold h)

end AHT.LowerBound.FourierSpace
