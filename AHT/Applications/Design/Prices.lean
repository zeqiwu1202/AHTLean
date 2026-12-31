import AHT.Applications.Design.Symmetric

/-! Compiani design. Integrals in η cover exactly its uniform support.
Shifting the price by any amount leaves the entire sine distribution
unchanged, including at the conditional-median threshold. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Prices

def swing (p : ℝ) := sin (10 * π * p)
def price (z u η : ℝ) := 2 * (z + η) + (1-u)
def base (z u : ℝ) := 2*z + 1-u

theorem translate (z u η : ℝ) : price z u η = base z u + 2*η := by
  unfold price base
  ring

theorem shift (a : ℝ) (f : ℝ → ℝ) :
    (∫ η in 0..(1/10:ℝ), f (swing (a + 2*η))) = ∫ η in 0..(1/10:ℝ), f (swing (2*η)) := by
  let g (η : ℝ) := f (swing (2*η))
  have hp : Function.Periodic g (1/10) := by
    intro x
    unfold g swing
    rw [show 10 * π * (2*(x+1/10)) = 10 * π * (2*x) + 2 * π by ring,sin_add_two_pi]
  have he : (fun η => f (swing (a+2*η))) = fun η => g (a/2+η) := by
    funext η
    unfold g
    rw [show 2*(a/2+η) = a + 2*η by ring]
  rw [he,intervalIntegral.integral_comp_add_left g,add_zero]
  simpa only [zero_add] using hp.intervalIntegral_add_eq (a/2) 0

theorem reflect (f : ℝ → ℝ) :
    (∫ η in 0..(1/10:ℝ), f (-swing (2*η))) = ∫ η in 0..(1/10:ℝ), f (swing (2*η)) := by
  let g (η : ℝ) := f (swing (2*η))
  have he : (fun η => f (-swing (2*η))) = fun η => g (1/10-η) := by
    funext η
    unfold g swing
    rw [show 10*π * (2*(1/10-η)) = 2*π - 10*π*(2*η) by ring,sin_two_pi_sub]
  rw [he,intervalIntegral.integral_comp_sub_left g,sub_self,sub_zero]

theorem mean_wave (a : ℝ) : (∫ η in 0..(1/10:ℝ), swing (a+2*η)) = 0 := by
  rw [shift a (fun t => t)]
  have h : (∫ η in 0..(1/10:ℝ), -swing (2*η)) = ∫ η in 0..(1/10:ℝ), swing (2*η) := reflect id
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem separation {r s : ℝ} (h : r ≠ s) (a : ℝ) :
    0 < ∫ η in 0..(1/10:ℝ), |r*swing (a+2*η)-s*swing (a+2*η)| := by
  rw [shift a (fun t => |r*t-s*t|)]
  apply intervalIntegral.integral_pos (by norm_num) (by unfold swing; fun_prop)
    (fun _ _ => abs_nonneg _)
  refine ⟨1/40,by constructor <;> norm_num,?_⟩
  unfold swing
  rw [show 10*π*(2*(1/40)) = π/2 by ring,sin_pi_div_two,mul_one,mul_one]
  exact abs_pos.mpr (sub_ne_zero.mpr h)

end Prices
end AHT.Applications.Design
