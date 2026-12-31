import AHT.Common.Pairing.Coding

/-! # Centered product integrals and their child expansions -/

namespace AHT.Common.Pairing
noncomputable section

open MeasureTheory

variable {Ω I J : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype I] [Fintype J]

def expand (a : ℝ) (u x : I → ℝ) := a + ∑ i, u i * x i

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem continuous_expand {X : Ω → I → ℝ} (h : ∀ i, Continuous (fun x => X x i))
    (a : ℝ) (u : I → ℝ) : Continuous (fun x => expand a u (X x)) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul (h i))

theorem integrable_compact {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_expand_mul {X : Ω → I → ℝ} (h : ∀ i, Continuous (fun x => X x i))
    (a : ℝ) (u : I → ℝ) {g : Ω → ℝ} (hg : Continuous g) :
    (∫ x, expand a u (X x) * g x ∂μ) =
      a * (∫ x, g x ∂μ) + ∑ i, u i * ∫ x, X x i * g x ∂μ := by
  have hi (i : I) : Integrable (fun x => u i * (X x i * g x)) μ :=
    integrable_compact (continuous_const.mul ((h i).mul hg))
  simp only [expand,add_mul,Finset.sum_mul,mul_assoc]
  rw [integral_add ((integrable_compact hg).const_mul _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => integral_const_mul _ _)

theorem integral_expand {X : Ω → I → ℝ} (h : ∀ i, Continuous (fun x => X x i))
    (a : ℝ) (u : I → ℝ) : (∫ x, expand a u (X x) ∂μ) =
      a + ∑ i, u i * (∫ x, X x i ∂μ) := by
  simpa using (integral_expand_mul (μ := μ) h a u (g := fun _ => 1) continuous_const)

/-- All mixed terms with a single centered factor integrate to zero.
The remaining bilinear part is the unnormalized child moment block. -/
theorem integral_centered {X : Ω → I → ℝ} {Y : Ω → J → ℝ}
    (hx : ∀ i, Continuous (fun x => X x i)) (hy : ∀ j, Continuous (fun x => Y x j))
    (zx : ∀ i, (∫ x, X x i ∂μ) = 0) (zy : ∀ j, (∫ x, Y x j ∂μ) = 0)
    (a b : ℝ) (u : I → ℝ) (v : J → ℝ) :
    (∫ x, expand b v (Y x) * expand a u (X x) ∂μ) =
      b*a + ∑ i, (∑ j, v j * ∫ x, Y x j * X x i ∂μ) * u i := by
  have ht (i : I) : (∫ x, expand b v (Y x) * X x i ∂μ) =
      ∑ j, v j * ∫ x, Y x j * X x i ∂μ := by
    rw [integral_expand_mul hy b v (hx i),zx,mul_zero,zero_add]
  have hg : (∫ x, expand b v (Y x) ∂μ) = b := by
    rw [integral_expand hy]
    simp [zy]
  simp_rw [mul_comm (expand b v _) (expand a u _)]
  rw [integral_expand_mul hx a u (continuous_expand hy b v),hg,mul_comm a b]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm (X _ i) (expand b v _),ht]
  exact mul_comm _ _

end
end AHT.Common.Pairing
