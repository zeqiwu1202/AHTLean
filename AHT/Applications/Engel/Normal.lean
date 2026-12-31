import AHT.Applications.Engel.Trace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Weighted normal equations. Singular designs and zero observation weights
are allowed, and the minimum is attained in the space of fitted values. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Mean
open Real Submodule
variable {ι : Type} [Fintype ι] (w y : ι → ℝ) (L : Submodule ℝ (ι → ℝ))

def loss (p : ι → ℝ) := ∑ i, w i * (y i - p i)^2

def normal (p : ι → ℝ) := ∀ u ∈ L, ∑ i, w i * (y i - p i) * u i = 0

def scaleWeight : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun p := WithLp.toLp _ fun i => √(w i) * p i
  map_add' p q := by ext; simp [mul_add]
  map_smul' c p := by ext; simp [mul_left_comm]

theorem solve (hw : ∀ i, 0 ≤ w i) : ∃ p ∈ L, normal w y L p := by
  let W := scaleWeight w
  let K := L.map W
  obtain ⟨p,hp,he⟩ := K.starProjection_apply_mem (W y)
  refine ⟨p,hp,fun u hu => ?_⟩
  have h := (mem_orthogonal K _).mp (sub_starProjection_mem_orthogonal (K := K) (W y))
    (W u) ⟨u,hu,rfl⟩
  rw [← he,← map_sub,PiLp.inner_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  simp only [W,scaleWeight,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    Pi.sub_apply,Real.inner_apply]
  have hs := sq_sqrt (hw i)
  linear_combination -(y i - p i) * u i * hs

theorem minimizes (hw : ∀ i, 0 ≤ w i) {p : ι → ℝ} (hp : p ∈ L)
    (hn : normal w y L p) {f : ι → ℝ} (hf : f ∈ L) : loss w y p ≤ loss w y f := by
  have he := hn (f-p) (L.sub_mem hf hp)
  calc
    _ = loss w y p - 2 * ∑ i, w i * (y i - p i) * (f-p) i := by rw [he]; ring
    _ ≤ _ := by
      rw [loss,loss,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply]
      nlinarith [mul_nonneg (hw i) (sq_nonneg (f i - p i))]

end AHT.Applications.Engel.Mean
