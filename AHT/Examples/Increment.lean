import AHT.Examples.Cutoff

/-! A fixed Sobolev ball of extensions for the localized increments.
A common smooth cutoff localizes both frequency bands. -/

open MeasureTheory AHT.LowerBound Real SchwartzMap FourierTransform
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace

variable {d : ℕ} {p γ R δ : ℝ}

def band (s : Set (Euclidean d)) (F : Euclidean d → ℂ) (x : Euclidean d) :=
  (∫ ξ in s, phase ξ x * F ξ).re

theorem split (hp : (d:ℝ) < 2*p) (y : Coeff d) (x : Euclidean d) (δ : ℝ) :
    value hp y x.ofLp = band (region d δ) (raw hp y) x + band (lowRegion d δ) (raw hp y) x := by
  have hc : (region d δ)ᶜ = lowRegion d δ := by ext; simp [region,lowRegion]
  have he := integral_add_compl (region_meas d δ) (phase_integrable x (raw_integrable hp y))
  rw [hc] at he
  rw [inversion,band,band,← Complex.add_re,he]
  rfl

theorem high_extension (hp : (d:ℝ) < 2*p) (hR : 0 ≤ R)
    {y : Coeff d} (hy : ‖y‖ ≤ R) (z : Euclidean d) (hd : 0 < δ) (h1 : δ ≤ 1) :
    ∃ u : Coeff d, ‖u‖ ≤ √((2:ℝ)^p) * R * δ^(p-(d:ℝ)/2) ∧ ∀ x : Euclidean d,
      value hp u x.ofLp = band (region d δ) (raw hp y) (z + δ • x) := by
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨hi,he⟩ := high_energy z hp' hd h1 (raw_integrable hp y) (energy_integrable hp y)
  obtain ⟨u,hu,hh⟩ := encode hp (high_int z hd (raw_integrable hp y)).aestronglyMeasurable hi
  have bound := Fourier.high_norm hp' hd hR (energy_integrable hp y)
    ((energy_norm hp y).le.trans (pow_le_pow_left₀ (norm_nonneg _) hy 2)) (hh.trans he)
  refine ⟨u,by simpa [Euclidean] using bound,?_⟩
  intro x
  rw [inversion,integral_congr hu,high_eval _ _ hd]
  rfl

def lowConstant (d : ℕ) (p γ R : ℝ) :=
  R * √(∫ x : Euclidean d, Fourier.weight γ p x ^ 2)

theorem low_extension (hp : (d:ℝ) < 2*p) (hg : γ < p - (d:ℝ)/2)
    (hg' : 0 < γ) (hγ : γ ≤ 1)
    {y : Coeff d} (hy : ‖y‖ ≤ R) (z : Euclidean d) (hd : 0 < δ)
    (E : Envelope p (𝓕 (toSchwartz (cutoff_smooth d 2) (cutoff_compact d 2)))) :
    ∃ u : Coeff d, ‖u‖ ≤ E.constant * lowConstant d p γ R * δ^γ ∧
      ∀ x : Euclidean d, ‖x.ofLp‖ ≤ 2 →
        value hp u x.ofLp = band (lowRegion d δ) (raw hp y) (z + δ • x) -
          band (lowRegion d δ) (raw hp y) z := by
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hγ' : γ < p - (Module.finrank ℝ (Euclidean d):ℝ)/2 := by simpa [Euclidean] using hg
  have hm := (raw_integrable hp y).aestronglyMeasurable
  have hf := energy_integrable hp y
  have hi := Fourier.low_integrable hp' hd hm hf
  obtain ⟨u,he,hu⟩ := low_coeff E hp hd z hm hi
  refine ⟨u,hu.trans ?_,?_⟩
  · have h := Fourier.low hγ' hg' hγ hd hm hf
    rw [energy_norm,sqrt_sq (norm_nonneg _)] at h
    rw [mul_assoc,mul_comm (lowConstant _ _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (sqrt_nonneg _))
      (by positivity))
  intro x hx
  rw [inversion,integral_congr he]
  refine low_eval z x E hd (raw_integrable hp y) hi ?_
  rw [schwartz_inverse]
  change (cutoff d 2 x.ofLp : ℂ) = 1
  rw [cutoff_one hx,Complex.ofReal_one]

theorem increment (hpos : 0 < d) (hp : (d:ℝ) < 2*p) (hg : γ < p - (d:ℝ)/2)
    (hg' : 0 < γ) (hγ : γ ≤ 1) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Coeff d, ‖y‖ ≤ R → ∀ z : Euclidean d,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ u : Coeff d, ‖u‖ ≤ C * δ^γ ∧
        ∀ x : Euclidean d, ‖x.ofLp‖ ≤ 2 →
          value hp u x.ofLp = value hp y (z + δ • x).ofLp - value hp y z.ofLp := by
  obtain ⟨E⟩ := envelope_exists hp (𝓕 (toSchwartz (cutoff_smooth d 2) (cutoff_compact d 2)))
  obtain ⟨M,hM,hχ⟩ := cutoff_product hp _ (cutoff_smooth d 2) (cutoff_compact d 2)
  let b := coefficients (cutoff_smooth d 2) (cutoff_compact d 2) hpos hp
  let A := √((2:ℝ)^p) * R
  let L := E.constant * lowConstant d p γ R
  have hA : 0 ≤ A := by unfold A; positivity
  have hL : 0 ≤ L := by unfold L Envelope.constant lowConstant; positivity
  have hc := constant_nonneg hp
  refine ⟨M*A + constant hp * A * ‖b‖ + L,by positivity,?_⟩
  intro y hy z δ hd h1
  obtain ⟨v,hv,hev⟩ := high_extension hp hR hy z hd h1
  obtain ⟨w,hw,hew⟩ := low_extension hp hg hg' hγ hy z hd E
  obtain ⟨vχ,hvχ,hevχ⟩ := hχ v
  let a := value hp v 0
  refine ⟨vχ - a • b + w,?_,?_⟩
  · have ha : |a| ≤ constant hp * (A * δ^(p-(d:ℝ)/2)) :=
      (embedding hp v 0).trans (mul_le_mul_of_nonneg_left hv hc)
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    rw [norm_smul,norm_eq_abs]
    have hχv := hvχ.trans (mul_le_mul_of_nonneg_left hv hM)
    apply (add_le_add (add_le_add hχv (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) hw).trans
    have he : δ^(p-(d:ℝ)/2) ≤ δ^γ := rpow_le_rpow_of_exponent_ge hd h1 hg.le
    change M * (A * _) + constant hp * (A * _) * ‖b‖ + L * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hM hA), mul_le_mul_of_nonneg_left he
      (show 0 ≤ constant hp * A * ‖b‖ by positivity)]
  intro x hx
  have ha : a = band (region d δ) (raw hp y) z := by simpa [a] using hev 0
  have hb : value hp b x.ofLp = 1 := by
    unfold b
    rw [smooth_value,cutoff_one hx]
  rw [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    hb,mul_one,hevχ,cutoff_one hx,one_mul,hev,hew x hx,ha,split hp y _ δ,split hp y z δ]
  ring

end AHT.Examples.Spectrum
