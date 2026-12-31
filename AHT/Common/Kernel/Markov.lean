import AHT.Common.Kernel.Push
import AHT.Common.Kernel.Join

/-! The product of transport, ring averaging and spectral damping is
a conditional expectation for an explicit coupling of the two cubes. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open Geometry ContinuousLinearMap
variable {b : ℕ} {D : Damping (CubeL2 d)} {θ : ℝ}
namespace OnRings
variable [NeZero d] (h : OnRings D u b θ)

def sumRealization (h : OnRings D u b θ) : Realization (perturbed D u θ) where
  law := sumLaw D u b θ
  probability := by
    constructor
    have he := congrArg (fun ρ : Measure (Point d) => ρ univ) h.sum_first
    change (sumLaw D u b θ).map Prod.fst univ = uniformCube d univ at he
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ (μ := uniformCube d)] at he
    exact he
  w := h.sum_first
  x := h.sum_second
  inner := h.sum_integral

include h
theorem mix {c : ℝ} (he : (1-c)*θ = c) :
    (smooth d u c).comp D.op =
      Geometry.blend c (perturbed D u θ) (ContinuousLinearMap.id ℝ (CubeL2 d)) := by
  have ha := D.vanish (averages d u).starProjection h.kills
  apply ContinuousLinearMap.ext
  intro f
  have hh : (averages d u).starProjection (D.op f) = (averages d u).starProjection f :=
    DFunLike.congr_fun ha f
  change c • D.op f + (1-c) • (averages d u).starProjection (D.op f) =
    (1-c) • ((averages d u).starProjection f - θ • (f - D.op f)) + c • f
  rw [hh,smul_sub,smul_smul,he,smul_sub,sub_sub_eq_add_sub,sub_add_cancel,add_comm]
end OnRings

def realization [NeZero d] {w : ℕ} (F : Iso (uniformCube d) (uniformCube w))
    (h : OnRings D u b θ) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (he : (1-c)*θ = c) :
    Realization ((transport F u c).comp D.op) := by
  rw [transport,ContinuousLinearMap.comp_assoc,h.mix he]
  exact transported F (Realization.blend hc h.sumRealization (diag d))

end AHT.Common.Kernel
