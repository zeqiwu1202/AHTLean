import AHT.Applications.Design.Symmetric

/-! Zhu DGP II. The inner expectation integrates out the standard
normal noise. The outer uniform integral averages over a sliding window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Zhu
open intervalIntegral
variable {f h : ℝ → ℝ} {a b : ℝ}

def window (f : ℝ → ℝ) (w : ℝ) := ∫ t in w-1..w+1, f t

def mean (f h : ℝ → ℝ) (w : ℝ) :=
  (1/2:ℝ) * ∫ u in (-1:ℝ)..1, ∫ v, f (w+u) + u + 1/10*v - h (w+u) ∂gaussianReal 0 1

def null (f : ℝ → ℝ) :=
  ∃ h, MonotoneOn h (Icc (-1) 2) ∧ ∀ᵐ w ∂volume.restrict (Icc (0:ℝ) 1), mean f h w = 0

theorem mean_noise (x y : ℝ) :
    (∫ v, x + 1/10*v - y ∂gaussianReal 0 1) = x-y := by
  have hi : Integrable (fun v : ℝ => v) (gaussianReal 0 1) :=
    integrable_of_mem_interior_integrableExpSet (by simp)
  have hj := hi.const_mul (1/10:ℝ)
  have hk : Integrable (fun v => x + 1/10*v) (gaussianReal 0 1) := (integrable_const x).add hj
  rw [MeasureTheory.integral_sub hk (integrable_const _),
    MeasureTheory.integral_add (integrable_const _) hj,MeasureTheory.integral_const_mul,
    integral_id_gaussianReal]
  simp

theorem mean_eq (hf : Continuous f) (hh : MonotoneOn h (Icc (-1) 2))
    (hw : a ∈ Icc (0:ℝ) 1) : mean f h a = (window f a - window h a)/2 := by
  have hs : MonotoneOn (fun u => h (a+u)) (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    have h₁ (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : a+x ∈ Icc (-1:ℝ) 2 :=
      ⟨by linarith [hw.1,hx.1],by linarith [hw.2,hx.2]⟩
    exact fun x hx y hy hxy => hh (h₁ x hx) (h₁ y hy) (by linarith)
  have hi : IntervalIntegrable (fun u => f (a+u)) volume (-1) 1 :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u => u) volume (-1:ℝ) 1 :=
    continuous_id.intervalIntegrable _ _
  unfold mean window
  simp_rw [mean_noise]
  rw [integral_sub (hi.add hj) hs.intervalIntegrable,integral_add hi hj,
    integral_comp_add_left f,integral_comp_add_left h,integral_id]
  simp only [sub_eq_add_neg]
  ring

theorem window_mono (hh : MonotoneOn h (Icc (-1) 2)) :
    MonotoneOn (window h) (Icc 0 1) := by
  have hs (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      w+x ∈ Icc (-1:ℝ) 2 :=
    ⟨by linarith [hw.1,hx.1],by linarith [hw.2,hx.2]⟩
  have hi (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun u => h (w+u)) volume (-1) 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact fun x hx y hy hxy => hh (hs w hw x hx) (hs w hw y hy) (by linarith)
  intro a ha b hb hab
  have he := integral_mono_on (by norm_num) (hi a ha) (hi b hb)
    (fun x hx => hh (hs a ha x hx) (hs b hb x hx) (by linarith))
  simpa only [integral_comp_add_left h,window,sub_eq_add_neg] using he

def contrast (f : ℝ → ℝ) (w : ℝ) := f (w+1)-f (w-1)

theorem increment (hf : Continuous f) (a b : ℝ) :
    window f b - window f a = ∫ w in a..b, contrast f w := by
  have hl : Continuous (fun w => f (w+1)) := by fun_prop
  have hr : Continuous (fun w => f (w-1)) := by fun_prop
  unfold contrast window
  rw [integral_sub (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    integral_comp_add_right,integral_comp_sub_right,
    integral_interval_sub_interval_comm (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    integral_symm (a := b-1) (b := a-1),integral_symm (a := b+1) (b := a+1)]
  ring

end Zhu
end AHT.Applications.Design
