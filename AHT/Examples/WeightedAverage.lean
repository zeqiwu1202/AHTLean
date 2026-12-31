import AHT.Examples.ProductKernel

/-! Integrability of the projected frequencies, and a bound on the
Sobolev norm of the resulting lower-dimensional representative. -/

open MeasureTheory AHT.LowerBound
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace
variable {m n d : ℕ} {p r : ℝ} {F : Euclidean m × Euclidean n → ℂ}
    {g : Euclidean n → ℂ}

theorem projected_energy (hp : 0 ≤ p)
    (hF : Integrable (Fourier.joint p F) (volume.prod volume))
    (hf : MemLp F 2 (volume.prod volume)) (hg : MemLp g 2 volume)
    (hm : AEStronglyMeasurable (fun x => ∫ y, F (x,y) * g y) volume) :
    Integrable (Fourier.energy p (fun x => ∫ y, F (x,y) * g y)) volume := by
  let A := ∫ y, ‖g y‖^2
  have ha : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hw : Continuous (Bump.weight p : Euclidean m → ℝ) :=
    (show Continuous (fun x : Euclidean m => (1:ℝ) + ‖x‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  refine (hF.integral_prod_left.mul_const A).mono'
    (hw.aestronglyMeasurable.mul (hm.norm.pow 2)) ?_
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hF.prod_right_ae, hi.prod_right_ae,
    hf.aestronglyMeasurable.prodMk_left] with x hx ht hm'
  have h := Fourier.complex_cauchy ((memLp_two_iff_integrable_sq_norm hm').mpr ht) hg
  rw [Fourier.energy,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 + ‖x‖ ^ 2) ^ p)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ha
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_) hx
    (Filter.Eventually.of_forall fun y => ?_)
  · change 0 ≤ _ * _
    positivity
  simp only [Fourier.joint]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) hp) (sq_nonneg _)

namespace Kernel
variable (w : Kernel r)

theorem symbol_bound (x : Euclidean n) : ‖w.symbol n x‖ ≤ 1 := by
  have h := norm_integral_le_integral_norm (μ := volume)
    (fun t : Euclidean n => phase x t * (w.euclidean n t : ℂ))
  simp only [norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,euclidean,
    abs_of_nonneg (w.density_nonneg _),one_mul] at h
  exact h.trans_eq ((coord_integral_eq _).trans (w.density_mass _))

theorem projection_integrable (hF : Integrable F (volume.prod volume)) :
    Integrable (fun z => F z * w.symbol n z.2) (volume.prod volume) := by
  apply hF.mul_bdd _ (Filter.Eventually.of_forall fun z => w.symbol_bound z.2)
  exact (w.symbol_sq n).aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd

def projected (F : Euclidean m × Euclidean n → ℂ) (x : Euclidean m) :=
  ∫ y, F (x,y) * w.symbol n y

theorem projection (e : Axes m n d) (hp : (d:ℝ) < 2*p) (hm : (m:ℝ) < 2*p)
    (y : Coeff d) :
    ∃ z : Coeff m, raw hm z =ᵐ[volume] w.projected (raw hp y ∘ assemble e) ∧
      ‖z‖^2 = ∫ x, Fourier.energy p (w.projected (raw hp y ∘ assemble e)) x := by
  obtain ⟨h1,h2,h3,_⟩ := rearranged_energy e hp y
  have h4 := (w.projection_integrable h1).integral_prod_left.aestronglyMeasurable
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  exact encode hm h4 (projected_energy hp' h3 h2 (w.symbol_sq n) h4)

end Kernel
end AHT.Examples.Spectrum
