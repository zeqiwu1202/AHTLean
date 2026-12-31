import AHT.Examples.Spectrum
import AHT.Examples.Localization

/-! Translation and dilation of the high-frequency part in the actual
Fourier coefficient space. -/

open MeasureTheory AHT.LowerBound Real
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace

variable {d : ℕ} {p γ δ R : ℝ} {F : Euclidean d → ℂ}

def region (d : ℕ) (δ : ℝ) := {x : Euclidean d | 1 < δ * ‖x‖}

theorem region_meas (d : ℕ) (δ : ℝ) : MeasurableSet (region d δ) :=
  measurableSet_lt measurable_const (measurable_const.mul continuous_norm.measurable)

def high (z : Euclidean d) (δ : ℝ) (F : Euclidean d → ℂ) (x : Euclidean d) :=
  (δ^d)⁻¹ • (phase (δ⁻¹ • x) z * (region d δ).indicator F (δ⁻¹ • x))

theorem high_int (z : Euclidean d) (hd : 0 < δ) (hf : Integrable F volume) :
    Integrable (high z δ F) volume := by
  have h : Continuous (fun x : Euclidean d => phase x z) :=
    phase_continuous.comp (continuous_id.prodMk continuous_const)
  have hi := (hf.indicator (region_meas d δ)).bdd_mul h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (phase_norm x z).le)
  exact ((integrable_comp_smul_iff volume _ (inv_ne_zero hd.ne')).mpr hi).smul ((δ^d)⁻¹)

def rescaled (p δ : ℝ) (F : Euclidean d → ℂ) (x : Euclidean d) :=
  (1 + δ ^ 2 * ‖x‖ ^ 2) ^ p * ‖F x‖ ^ 2

theorem rescaled_int (hp : 0 ≤ p) (hd : 0 < δ) (h1 : δ ≤ 1)
    (hf : Integrable F volume) (hi : Integrable (Fourier.energy p F) volume) :
    Integrable (rescaled p δ F) volume := by
  have hc : Continuous (fun x : Euclidean d => (1 + δ ^ 2 * ‖x‖ ^ 2) ^ p) :=
    (show Continuous (fun x : Euclidean d => (1:ℝ) + δ ^ 2 * ‖x‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  apply hi.mono' (hc.aestronglyMeasurable.mul (hf.aestronglyMeasurable.norm.pow 2))
  filter_upwards with x
  change ‖rescaled p δ F x‖ ≤ _
  unfold rescaled Fourier.energy
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
    (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hd.le h1))) hp)
      (sq_nonneg _)

theorem high_energy_at (z : Euclidean d) (p : ℝ) (hd : 0 < δ) (x : Euclidean d) :
    Fourier.energy p (high z δ F) (δ • x) =
      (δ^d)⁻¹ ^ 2 * (region d δ).indicator (rescaled p δ F) x := by
  rw [Fourier.energy,high,inv_smul_smul₀ hd.ne',norm_smul,norm_smul,norm_mul,
    phase_norm,one_mul,norm_eq_abs,norm_eq_abs,abs_of_pos hd,abs_of_pos (by positivity),
    mul_pow,mul_pow]
  by_cases hx : x ∈ region d δ
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,rescaled]
    ring
  simp [Set.indicator_of_notMem hx]

theorem high_energy (z : Euclidean d) (hp : 0 ≤ p) (hd : 0 < δ) (h1 : δ ≤ 1)
    (hf : Integrable F volume) (hi : Integrable (Fourier.energy p F) volume) :
    Integrable (Fourier.energy p (high z δ F)) volume ∧
    (∫ x, Fourier.energy p (high z δ F) x) = Fourier.scaled volume p δ F := by
  constructor
  · rw [← integrable_comp_smul_iff volume _ hd.ne']
    simp_rw [high_energy_at z p hd]
    exact ((rescaled_int hp hd h1 hf hi).indicator (region_meas d δ)).const_mul _
  have he := Measure.integral_comp_smul_of_nonneg volume
    (Fourier.energy p (high z δ F)) δ (hR := hd.le)
  simp_rw [high_energy_at z p hd] at he
  rw [integral_const_mul,integral_indicator (region_meas d δ),smul_eq_mul] at he
  have hk : Module.finrank ℝ (Euclidean d) = d := by simp [Euclidean]
  rw [hk] at he
  rw [Fourier.scaled,hk,rpow_neg hd.le,rpow_natCast]
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d hd.ne'))
  rw [← he,sq,mul_assoc]
  rfl

theorem high_eval (z x : Euclidean d) (hd : 0 < δ) :
    integral (high z δ F) x =
      (∫ ξ in region d δ, phase ξ (z + δ • x) * F ξ).re := by
  rw [integral,← integral_indicator (region_meas d δ)]
  congr 1
  apply smul_right_injective ℂ (show (δ^d:ℝ)⁻¹ ≠ 0 by positivity)
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => phase ξ x * high z δ F ξ) δ (hR := hd.le)
  rw [show Module.finrank ℝ (Euclidean d) = d by simp [Euclidean]] at he
  dsimp only at he ⊢
  rw [← he,← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [high,inv_smul_smul₀ hd.ne']
  by_cases hξ : ξ ∈ region d δ
  · rw [Set.indicator_of_mem hξ,Set.indicator_of_mem hξ,phase,phase,phase,
      real_inner_smul_left,inner_add_right,real_inner_smul_right,wave_add,
      mul_smul_comm,← mul_assoc,mul_comm (wave (δ * _))]
  simp [Set.indicator_of_notMem hξ]

end AHT.Examples.Spectrum
