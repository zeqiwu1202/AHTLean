import AHT.UpperBound.Overlap
import AHT.UpperBound.Lipschitz
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Lemma B.6 for arbitrary Euclidean directions, including both choices
of q. The only matrix identity required is the population Gram identity. -/
open MeasureTheory Filter Set Finset
noncomputable section
namespace AHT
variable {ι Z : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
    {μ : Measure Z} {q : ι → Z → ℝ}

def linearForm (q : ι → Z → ℝ) (v : EuclideanSpace ℝ ι) (z : Z) := ∑ i, v i * q i z

theorem linearForm_sq (v : EuclideanSpace ℝ ι) (hq : ∀ i, MemLp (q i) 2 μ)
    (gram : ∀ i j, ∫ z, q i z * q j z ∂μ = if i = j then 1 else 0) :
    ∫ z, (linearForm q v z)^2 ∂μ = ‖v‖ ^ 2 := by
  let t (i j : ι) (z : Z) := (v i * v j) * (q i z * q j z)
  have hx (z : Z) : (linearForm q v z)^2 = ∑ i, ∑ j, t i j z := by
    rw [linearForm, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have ht (i j : ι) : Integrable (t i j) μ :=
    ((hq i).integrable_mul (hq j)).const_mul _
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ht i j),
    EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  unfold t
  simp_rw [integral_const_mul, gram]
  simp [mul_ite, Real.norm_eq_abs, sq]

namespace Design.ConditionalDensity
variable {H X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {D : Design H X W Z} [IsProbabilityMeasure μ] {B : ℝ}

theorem weighted_threshold_overlap (F : D.ConditionalDensity μ B) (hB : 0 ≤ B)
    {l u : X → ℝ} (hl : Measurable l) (hu : Measurable u)
    {η : ℝ} (hη : 0 ≤ η) (hwidth : ∀ x, u x - l x ≤ η)
    (hm : ∀ i, Measurable[D.info] (q i)) (hq : ∀ i, MemLp (q i) 2 μ)
    (gram : ∀ i j, ∫ z, q i z * q j z ∂μ = if i = j then 1 else 0)
    (v : EuclideanSpace ℝ ι) :
    (∫ z in D.strip l u, (linearForm q v z)^2 ∂μ) ≤ B * η * ‖v‖^2 ∧
    (∫ z in D.strip l u, |linearForm q v z| ∂μ) ≤ B * η * ‖v‖ := by
  apply F.overlap hl hu hη hwidth hB _ _ (norm_nonneg v) (linearForm_sq v hq gram)
  · exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hm i)
  · exact memLp_finsetSum _ fun i _ => (hq i).const_mul _

end Design.ConditionalDensity
end AHT
