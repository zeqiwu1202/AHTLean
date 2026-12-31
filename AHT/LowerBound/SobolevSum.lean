import AHT.LowerBound.SobolevScaling

/-! Bound a smooth function plus an arbitrary multiple of the auxiliary
profile in the Fourier norm. -/
noncomputable section
open MeasureTheory Finset FourierTransform SchwartzMap
open scoped ContDiff
namespace AHT.LowerBound.Bump

variable {d : ℕ} {p : ℝ} {f g : Point d → ℝ}

theorem fourierNorm_nonneg (p : ℝ) (f : Point d → ℝ) : 0 ≤ fourierNorm p f :=
  Real.sqrt_nonneg _

theorem fourierNorm_sq (p : ℝ) (f : Point d → ℝ) :
    fourierNorm p f ^ 2 = ∫ x, weight p x * spectral f x :=
  Real.sq_sqrt (integral_nonneg (weighted_nonneg f p))

theorem spectral_weighted (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hg' : HasCompactSupport g)
    (b : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x : Euclidean d) :
    a*c * spectral (fun t => f t + b * g t) x ≤
      (a+c) * (c * spectral f x + a*b^2 * spectral g x) := by
  let u := toSchwartz hf hf'
  let v := toSchwartz hg hg'
  have he : (fun t : Euclidean d => (↑(f t.ofLp + b * g t.ofLp) : ℂ)) =
      ⇑(u + (b:ℂ) • v) := by
    funext t
    rw [Complex.ofReal_add,Complex.ofReal_mul]
    rfl
  rw [spectral,he,← fourier_coe,FourierTransform.fourier_add,FourierTransform.fourier_smul,
    SchwartzMap.add_apply,SchwartzMap.smul_apply,
    spectral_eq hf hf',spectral_eq hg hg']
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (by positivity)).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  change a*c * (‖𝓕 u x‖ + |b| * ‖𝓕 v x‖)^2 ≤
    (a+c) * (c * ‖𝓕 u x‖^2 + a*b^2 * ‖𝓕 v x‖^2)
  rw [← sq_abs b]
  nlinarith only [sq_nonneg (c * ‖𝓕 u x‖ - a * |b| * ‖𝓕 v x‖)]

theorem fourier_triangle (hd : 0 < d) (hp : 0 ≤ p)
    (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hg' : HasCompactSupport g) (b : ℝ) :
    fourierNorm p (fun t => f t + b * g t) ≤ fourierNorm p f + |b| * fourierNorm p g := by
  have hi := (weighted_energy hf hf' hd hp (Nat.le_ceil p) le_rfl).1
  have hj := (weighted_energy hg hg' hd hp (Nat.le_ceil p) le_rfl).1
  have hk : ContDiff ℝ ∞ (fun t => f t + b * g t) :=
    hf.add (contDiff_const.mul hg)
  have hl : HasCompactSupport (fun t => f t + b * g t) :=
    hf'.add (hg'.smul_left (f := fun _ => b))
  have hm := (weighted_energy hk hl hd hp (Nat.le_ceil p) le_rfl).1
  apply le_of_forall_pos_le_add
  intro ε hε
  have hf₀ := fourierNorm_nonneg p f
  have hg₀ := fourierNorm_nonneg p g
  let a := fourierNorm p f + ε/2
  let c := |b| * fourierNorm p g + ε/2
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hu : a*c * (∫ x, weight p x * spectral (fun t => f t + b * g t) x) ≤
      (a+c) * (c * (∫ x, weight p x * spectral f x) +
        a*b^2 * ∫ x, weight p x * spectral g x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi.const_mul _) (hj.const_mul _), ← integral_const_mul]
    refine integral_mono (hm.const_mul _) (((hi.const_mul _).add (hj.const_mul _)).const_mul _) ?_
    intro x
    convert mul_le_mul_of_nonneg_left (spectral_weighted hf hf' hg hg' b ha hc x)
      (show 0 ≤ weight p x by unfold weight; positivity) using 1 <;> ring
  rw [← fourierNorm_sq,← fourierNorm_sq,← fourierNorm_sq] at hu
  have h₁ := pow_le_pow_left₀ hf₀ (show fourierNorm p f ≤ a by unfold a; linarith) 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg (abs_nonneg b) hg₀)
    (show |b| * fourierNorm p g ≤ c by unfold c; linarith) 2
  rw [mul_pow,sq_abs] at h₂
  rw [show fourierNorm p f + |b| * fourierNorm p g + ε = a+c by unfold a c; ring]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos ha hc)
  refine hu.trans ?_
  rw [mul_assoc a (b^2)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hc.le)
    (mul_le_mul_of_nonneg_left h₂ ha.le)) (by positivity : 0 ≤ a+c)).trans_eq ?_
  ring

theorem spectral_add (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hg' : HasCompactSupport g)
    (b : ℝ) (x : Euclidean d) :
    spectral (fun t => f t + b * g t) x ≤ 2 * (spectral f x + b^2 * spectral g x) := by
  let u := toSchwartz hf hf'
  let v := toSchwartz hg hg'
  have he : (fun t : Euclidean d => (↑(f t.ofLp + b * g t.ofLp) : ℂ)) =
      ⇑(u + (b:ℂ) • v) := by
    funext t
    rw [Complex.ofReal_add,Complex.ofReal_mul]
    rfl
  rw [spectral,he,← fourier_coe,FourierTransform.fourier_add,FourierTransform.fourier_smul,
    SchwartzMap.add_apply,SchwartzMap.smul_apply,
    spectral_eq hf hf',spectral_eq hg hg']
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  change (‖𝓕 u x‖ + |b| * ‖𝓕 v x‖)^2 ≤ 2 * (‖𝓕 u x‖^2 + b^2 * ‖𝓕 v x‖^2)
  rw [← sq_abs b]
  nlinarith only [sq_nonneg (‖𝓕 u x‖ - |b| * ‖𝓕 v x‖)]

theorem fourier_add_bound (hd : 0 < d) (hp : 0 ≤ p)
    (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hg' : HasCompactSupport g) (b : ℝ) :
    fourierNorm p (fun t => f t + b * g t) ≤ 2 * (fourierNorm p f + |b| * fourierNorm p g) := by
  have hi := (weighted_energy hf hf' hd hp (Nat.le_ceil p) le_rfl).1
  have hj := (weighted_energy hg hg' hd hp (Nat.le_ceil p) le_rfl).1
  have hk : ContDiff ℝ ∞ (fun t => f t + b * g t) :=
    hf.add (contDiff_const.mul hg)
  have hl : HasCompactSupport (fun t => f t + b * g t) :=
    hf'.add (hg'.smul_left (f := fun _ => b))
  have hm := (weighted_energy hk hl hd hp (Nat.le_ceil p) le_rfl).1
  have hu : (∫ x, weight p x * spectral (fun t => f t + b * g t) x) ≤
      2 * ((∫ x, weight p x * spectral f x) + b^2 * ∫ x, weight p x * spectral g x) := by
    rw [← integral_const_mul,← integral_add hi (hj.const_mul _),← integral_const_mul]
    refine integral_mono hm ((hi.add (hj.const_mul _)).const_mul _) ?_
    intro x
    convert mul_le_mul_of_nonneg_left (spectral_add hf hf' hg hg' b x)
      (show 0 ≤ weight p x by unfold weight; positivity) using 1
    ring
  rw [← fourierNorm_sq,← fourierNorm_sq,← fourierNorm_sq] at hu
  have hp' := fourierNorm_nonneg p f
  have hq' := fourierNorm_nonneg p g
  apply le_of_sq_le_sq _ (by positivity)
  rw [← sq_abs b] at hu
  nlinarith only [hu,sq_nonneg (fourierNorm p f + 2 * |b| * fourierNorm p g),
    sq_nonneg (fourierNorm p f),sq_nonneg (|b| * fourierNorm p g),
    mul_nonneg (mul_nonneg hp' (abs_nonneg b)) hq']

end AHT.LowerBound.Bump
