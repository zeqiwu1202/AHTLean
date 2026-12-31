import AHT.Examples.Spectrum

/-! Bessel norms, interpolation on the full space and the scaled
Young inequality. These work for arbitrary positive smoothness,
including exponents below the threshold for point evaluation. -/
open MeasureTheory Real AHT.LowerBound AHT.Examples
open AHT.LowerBound.Bump
noncomputable section

namespace AHT.Common.Approximation

export AHT.LowerBound.Bump (interpolate_integral)

variable {d : ℕ} {p s θ : ℝ} {F : Euclidean d → ℂ}

def sobolev (s : ℝ) (F : Euclidean d → ℂ) := √(∫ x, Fourier.energy s F x)

theorem sobolev_nonneg (s : ℝ) (F : Euclidean d → ℂ) : 0 ≤ sobolev s F :=
  Real.sqrt_nonneg _

theorem sobolev_zero (F : Euclidean d → ℂ) :
    sobolev 0 F = √(∫ x, ‖F x‖ ^ 2) := by simp [sobolev,Fourier.energy]

theorem sobolev_raw (hp : (d:ℝ) < 2*p) (y : FourierSpace.Coeff d) :
    sobolev p (Spectrum.raw hp y) = ‖y‖ := by
  rw [sobolev,Spectrum.energy_norm,Real.sqrt_sq (norm_nonneg _)]

theorem energy_nn (s : ℝ) (F : Euclidean d → ℂ) (x : Euclidean d) :
    0 ≤ Fourier.energy s F x := by unfold Fourier.energy; positivity

theorem energy_mono (h : s ≤ p) (F : Euclidean d → ℂ) (x : Euclidean d) :
    Fourier.energy s F x ≤ Fourier.energy p F x := by
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) h) (sq_nonneg _)

theorem energy_lower (h : s ≤ p) (hF : AEStronglyMeasurable F volume) (hI : Integrable (Fourier.energy p F)) :
    Integrable (Fourier.energy s F) := by
  have hc : Continuous (fun x : Euclidean d => (1 + ‖x‖ ^ 2) ^ s) :=
    (show Continuous (fun x : Euclidean d => (1:ℝ) + ‖x‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  exact hI.mono_nonneg (hc.aestronglyMeasurable.mul (hF.norm.pow 2))
    (Filter.Eventually.of_forall (energy_nn s F))
    (Filter.Eventually.of_forall (energy_mono h F))

theorem interpolate (hp : 0 < p) (hs : 0 < s) (hsp : s < p)
    (hF : AEStronglyMeasurable F volume) (hI : Integrable (Fourier.energy p F)) :
    sobolev s F ≤ sobolev p F ^ (s/p) * sobolev 0 F ^ (1-s/p) := by
  have hθ : 0 < s/p := div_pos hs hp
  have hθ' : s/p < 1 := (div_lt_one hp).mpr hsp
  have h := interpolate_integral hI (energy_lower hp.le hF hI)
    (energy_nn p F) (energy_nn 0 F) hθ hθ'
  have he (x : Euclidean d) : Fourier.energy p F x ^ (s/p) *
      Fourier.energy 0 F x ^ (1-s/p) = Fourier.energy s F x := by
    rw [Fourier.energy,Fourier.energy,Fourier.energy,Real.rpow_zero,one_mul,
      Real.mul_rpow (by positivity) (by positivity),mul_assoc,
      ← Real.rpow_add_of_nonneg (by positivity) hθ.le (sub_nonneg.mpr hθ'.le),
      show s/p + (1-s/p) = 1 by ring, Real.rpow_one,← Real.rpow_mul (by positivity),mul_div_cancel₀ _ hp.ne']
  simp_rw [he] at h
  have ht {a b : ℝ} (ha : 0 ≤ a) : √(a ^ b) = √a ^ b := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul ha,← Real.rpow_mul ha,mul_comm]
  have h₁ := integral_nonneg (μ := volume) (f := Fourier.energy p F) (fun x => energy_nn p F x)
  have h₀ := integral_nonneg (μ := volume) (f := Fourier.energy 0 F) (fun x => energy_nn 0 F x)
  exact (Real.sqrt_le_sqrt h).trans_eq (by
    rw [Real.sqrt_mul (by positivity),ht h₁,ht h₀]; rfl)

theorem young {A : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t L : ℝ, 0 ≤ t → 0 ≤ L →
      A * L^θ * t^(1-θ) ≤ (1/2:ℝ)*t + C*L := by
  let B := (2*A)^θ⁻¹
  have hb : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  refine ⟨B/2,by positivity,?_⟩
  intro t L ht hL
  have h := Real.geom_mean_le_arith_mean2_weighted hθ.le (sub_nonneg.mpr hθ')
    (mul_nonneg hb hL) ht (by ring)
  rw [Real.mul_rpow hb hL,show B ^ θ = 2*A from
    Real.rpow_inv_rpow (by positivity) hθ.ne'] at h
  linarith [mul_le_of_le_one_left (mul_nonneg hb hL) hθ',
    mul_le_of_le_one_left ht (sub_le_self 1 hθ.le)]

end AHT.Common.Approximation
