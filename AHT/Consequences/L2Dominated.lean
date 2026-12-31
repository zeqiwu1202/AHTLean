import AHT.Consequences.Secant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated convergence in real L² and conditional expectation -/

namespace AHT.Consequences.Drift
noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Z : Type*} {m' : MeasurableSpace Z} [m : MeasurableSpace Z] {μ : Measure Z}

theorem dominated {f : ℝ → Z → ℝ} {g : Z → ℝ} (hf : ∀ t, MemLp (f t) 2 μ)
    (hg : MemLp g 2 μ) (hb : ∀ t z, |f t z| ≤ g z)
    (hc : ∀ᵐ z ∂μ, ContinuousAt (fun t => f t z) 0) :
    Tendsto (fun t => (hf t).toLp _) (𝓝 0) (𝓝 ((hf 0).toLp _)) := by
  let Q := fun (t : ℝ) z => (f t z - f 0 z)^2
  have hm (t) : AEStronglyMeasurable (Q t) μ :=
    (((hf t).aestronglyMeasurable.sub (hf 0).aestronglyMeasurable).pow 2)
  have hle (t z) : ‖Q t z‖ ≤ 4 * g z ^ 2 := by
    have h : |f t z - f 0 z| ≤ g z + g z :=
      (abs_sub _ _).trans (add_le_add (hb t z) (hb 0 z))
    unfold Q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by ring)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝 (0:ℝ)) (F := Q) (f := fun _ => (0:ℝ)) (fun z => 4 * g z ^ 2)
    (.of_forall hm) (.of_forall fun t => .of_forall (hle t)) (hg.integrable_sq.const_mul 4)
    (by
      filter_upwards [hc] with z hz
      simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
        ((hz.tendsto.sub (tendsto_const_nhds (x := f 0 z))).pow 2))
  have he (t) : ∫ z, Q t z ∂μ = ‖(hf t).toLp _ - (hf 0).toLp _‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf t).toLp _) ((hf 0).toLp _),
      (hf t).coeFn_toLp,(hf 0).coeFn_toLp] with z hs hz hy
    unfold Q
    rw [Real.inner_apply,hs,Pi.sub_apply,hz,hy,sq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [he,Real.sqrt_sq (norm_nonneg _),integral_zero,Real.sqrt_zero] using ht.sqrt

def given (hm : m' ≤ m) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (lpMeas ℝ ℝ m' 2 μ).subtypeL.comp (condExpL2 ℝ ℝ hm)

theorem given_ae [IsFiniteMeasure μ] (hm : m' ≤ m)
    {f : Z → ℝ} (hf : MemLp f 2 μ) : ⇑(given hm (hf.toLp _)) =ᵐ[μ] μ[f | m'] :=
  hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm

end
end AHT.Consequences.Drift
