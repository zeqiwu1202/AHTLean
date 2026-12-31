import AHT.Common.Kernel.Series

/-! The countable sum of the block measures realizes the non-atomic part
of the transition. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open Geometry ContinuousLinearMap
variable {b : ℕ} {D : Damping (CubeL2 d)} {θ : ℝ}

def block (D : Damping (CubeL2 d)) (u b : ℕ) (θ : ℝ) (j : ℕ) :=
  tilt (piece d u j) (piece d u j)
    (localDensity (piece d u j) (vector D b j) (weight D b j θ))

def sumLaw (D : Damping (CubeL2 d)) (u b : ℕ) (θ : ℝ) :=
  Measure.sum (block D u b θ)

namespace OnRings
variable (h : OnRings D u b θ)
include h

theorem block_integral (f g : CubeL2 d) (j : ℕ) :
    ∫ z, f z.2 * g z.1 ∂block D u b θ j =
      ∫ x, perturbed D u θ f x * g x ∂piece d u j := by
  rw [block,local_integral (h.balanced j) ((Lp.memLp _).restrict _)
    ((Lp.memLp f).restrict _) ((Lp.memLp g).restrict _)]
  apply integral_congr_ae
  filter_upwards [h.piece_formula f j] with x hx
  rw [hx]

variable [NeZero d]

theorem sum_first : (sumLaw D u b θ).map Prod.fst = uniformCube d := by
  rw [sumLaw,Measure.map_sum measurable_fst.aemeasurable]
  have he (j) : (block D u b θ j).map Prod.fst = piece d u j := (h.balanced j).first
  simp_rw [he]
  exact piece_sum d h.step

theorem sum_second : (sumLaw D u b θ).map Prod.snd = uniformCube d := by
  rw [sumLaw,Measure.map_sum measurable_snd.aemeasurable]
  have he (j) : (block D u b θ j).map Prod.snd = piece d u j := (h.balanced j).second
  simp_rw [he]
  exact piece_sum d h.step

theorem sum_integral (f g : CubeL2 d) :
    ⟪perturbed D u θ f,g⟫ = ∫ z, f z.2 * g z.1 ∂sumLaw D u b θ := by
  have hi : Integrable (fun z => f z.2 * g z.1) (sumLaw D u b θ) :=
    operator.integrable ⟨measurable_snd,h.sum_second⟩ ⟨measurable_fst,h.sum_first⟩ f g
  have hj : Integrable (fun x => perturbed D u θ f x * g x) (Measure.sum (piece d u)) := by
    rw [piece_sum d h.step]
    exact (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [L2.inner_def]
  simp_rw [Real.inner_apply]
  have he := integral_sum_measure hj
  rw [piece_sum d h.step] at he
  rw [he,sumLaw,integral_sum_measure hi]
  exact tsum_congr fun j => (h.block_integral f g j).symm

end OnRings
end AHT.Common.Kernel
