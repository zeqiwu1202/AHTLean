import AHT.Examples.DualEnergy

/-! Sobolev representatives for weighted averages on affine index
level sets. This uses the same frequency integral as additive averages. -/

open MeasureTheory AHT.LowerBound Real
noncomputable section
namespace AHT.Examples.SingleIndex
open Bump Spectrum FourierSpace

variable {n d : ℕ} {β : Point d} {σ p : ℝ}

def line (s : ℝ) : Point 1 := fun _ => s

def projectionConstant (n d : ℕ) (p : ℝ) (w : Kernel (1/4)) :=
  √(factor n d ^ p * ∫ t, ‖w.symbol n t‖^2)

theorem plane_formula (e : Axes 1 n d) (hb : UnitOne β) (hσ : |σ| = 1)
    (hp : (d:ℝ) < 2*p) (hm : ((1:ℕ):ℝ) < 2*p) (w : Kernel (1/4))
    (y : Coeff d) (z : Coeff 1)
    (he : raw hm z =ᵐ[volume] w.projected (rotateSpectrum e β σ (raw hp y))) (s : ℝ) :
    value hm z (line s) =
      ∫ t : Point n, w.density n t * value hp y (shift β σ s (plane e β σ t)) := by
  rw [inversion,integral_congr he,← w.projection_formula (dual_energy e hb hσ hp y).1,
    ← coord_integral_eq]
  apply integral_congr_ae
  filter_upwards with t
  rw [inversion hp,Spectrum.integral,
    ← (dual_volume e β σ).integral_comp (dual e β σ).measurableEmbedding]
  change w.euclidean n t * _ = w.euclidean n t * _
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  rw [rotateSpectrum,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  have h := wave_pairing e β hσ x ((coordinates 1).symm (line s)) t
  exact congrArg (· * raw hp y x) h.symm

theorem project_plane (e : Axes 1 n d) (hb : UnitOne β) (hσ : |σ| = 1)
    (hp : (d:ℝ) < 2*p) (hm : ((1:ℕ):ℝ) < 2*p) (w : Kernel (1/4)) (y : Coeff d) :
    ∃ z : Coeff 1, ‖z‖ ≤ projectionConstant n d p w * ‖y‖ ∧ ∀ s,
      value hm z (line s) =
      ∫ t : Point n, w.density n t * value hp y (shift β σ s (plane e β σ t)) := by
  obtain ⟨h1,h2,h3,h4⟩ := dual_energy e hb hσ hp y
  have hm' := (w.projection_integrable h1).integral_prod_left.aestronglyMeasurable
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨z,hz,he⟩ := encode hm hm' (projected_energy hp' h3 h2 (w.symbol_sq n) hm')
  refine ⟨z,?_,plane_formula e hb hσ hp hm w y z hz⟩
  have hn : 0 ≤ ∫ t, ‖w.symbol n t‖^2 := integral_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,sq_sqrt
    (mul_nonneg (rpow_nonneg (factor_pos n d).le p) hn),mul_right_comm _ _ (‖y‖^2),he]
  exact (Fourier.average hp' h3 h2 (w.symbol_sq n)).trans
    (mul_le_mul_of_nonneg_right h4 hn)

theorem on_plane (e : Axes 1 n d) (hb : UnitOne β) (hσ : |σ| = 1) (w : Kernel (1/4))
    (f : Point d → ℝ) (s b : ℝ)
    (hf : ∀ z : Point d, index β z = 0 → (∀ i, |z i| ≤ 1/2) → f (shift β σ s z) = b) :
    (∫ t : Point n, w.density n t * f (shift β σ s (plane e β σ t))) = b := by
  calc
    _ = (∫ t : Point n, w.density n t * b) := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : w.density n t = 0
      · rw [ht,zero_mul,zero_mul]
      have hy (i) := (abs_lt.mpr (w.support (w.density_support t ht i))).le
      rw [hf _ (plane_orthogonal e hb hσ t) (plane_bound e hb hσ hy)]
    _ = b := by rw [integral_mul_const,w.density_mass,one_mul]

end AHT.Examples.SingleIndex
