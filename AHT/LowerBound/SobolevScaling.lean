import AHT.LowerBound.FrequencyBound

/-! The inhomogeneous Fourier H^p norm of a disjoint sum of bumps.
The formula is applied only to smooth compactly supported functions. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Bump

variable {d J : ℕ} {s p : ℝ} {P : Shape d}

def fourierNorm (p : ℝ) (f : Point d → ℝ) :=
  √(∫ x, weight p x * spectral f x)

private theorem powLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {θ : ℝ}
    (h : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hθ : 0 < θ) :
    MemLp (fun x => f x ^ θ) (ENNReal.ofReal θ⁻¹) μ := by
  have hm := (memLp_one_iff_integrable.mpr h).norm_rpow_div (ENNReal.ofReal θ)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _),ENNReal.toReal_ofReal hθ.le,
    one_div,ENNReal.ofReal_inv_of_pos hθ] using hm

theorem interpolate_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    {θ : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hθ : 0 < θ) (hθ' : θ < 1) :
    (∫ x, f x ^ θ * g x ^ (1-θ) ∂μ) ≤
      (∫ x, f x ∂μ) ^ θ * (∫ x, g x ∂μ) ^ (1-θ) := by
  have hq := sub_pos.mpr hθ'
  have hc : Real.HolderConjugate θ⁻¹ (1-θ)⁻¹ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ hθ).mpr hθ',by simp⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf₀ x) _)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hg₀ x) _)
    (powLp hf hf₀ hθ) (powLp hg hg₀ hq)
  simpa only [one_div,inv_inv,Real.rpow_rpow_inv (hf₀ _) hθ.ne',
    Real.rpow_rpow_inv (hg₀ _) hq.ne'] using h

def Shape.integerConstant (P : Shape d) (p : ℝ) :=
  √(((d:ℝ)+1)^p * (P.energyAt 0 + d * P.energyAt ⌈p⌉₊))

def Shape.constant (P : Shape d) (p : ℝ) :=
  let k : ℝ := ⌊p⌋₊
  if p = k then P.integerConstant k else
    P.integerConstant (k+1) ^ (p-k) * P.integerConstant k ^ (1-(p-k))

theorem Shape.integerConstant_nonneg (P : Shape d) (p : ℝ) : 0 ≤ P.integerConstant p :=
  Real.sqrt_nonneg _

theorem Shape.constant_nonneg (P : Shape d) (p : ℝ) : 0 ≤ P.constant p := by
  dsimp only [Shape.constant]
  split
  · exact P.integerConstant_nonneg _
  · exact mul_nonneg (Real.rpow_nonneg (P.integerConstant_nonneg _) _)
      (Real.rpow_nonneg (P.integerConstant_nonneg _) _)

theorem fourier_interpolate {f : Point d → ℝ} {k : ℝ}
    (hk : k < p) (hp : p < k+1)
    (h₀ : Integrable (fun x => weight k x * spectral f x) volume)
    (h₁ : Integrable (fun x => weight (k+1) x * spectral f x) volume) :
    fourierNorm p f ≤ fourierNorm (k+1) f ^ (p-k) * fourierNorm k f ^ (1-(p-k)) := by
  have ht := sub_pos.mpr hk
  have hu : p-k < 1 := by linarith
  have h := interpolate_integral h₁ h₀ (weighted_nonneg f _) (weighted_nonneg f _) ht hu
  have he (x : Euclidean d) :
      (weight (k+1) x * spectral f x) ^ (p-k) *
      (weight k x * spectral f x) ^ (1-(p-k)) = weight p x * spectral f x := by
    have hf : 0 ≤ spectral f x := sq_nonneg _
    unfold weight
    rw [Real.mul_rpow (by positivity) hf,Real.mul_rpow (by positivity) hf,
      mul_mul_mul_comm,← Real.rpow_add_of_nonneg hf ht.le (sub_nonneg.mpr hu.le),
      show p-k + (1-(p-k)) = 1 by ring,Real.rpow_one,
      ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity),show (k+1)*(p-k)+k*(1-(p-k)) = p by ring]
  simp_rw [he] at h
  have hr {a b : ℝ} (ha : 0 ≤ a) : √(a ^ b) = √a ^ b := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ha,← Real.rpow_mul ha,mul_comm]
  have hm (s : ℝ) := integral_nonneg (μ := volume) (f := fun x => weight s x * spectral f x) (weighted_nonneg f s)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Real.rpow_nonneg (hm _) _),hr (hm _),hr (hm _)]
  rfl

def rms (u : Fin J → ℝ) := √((∑ j, (u j)^2)/J)

theorem rms_le {u : Fin J → ℝ} {z : ℝ} (hz : 0 ≤ z) (hu : ∀ i, |u i| ≤ z) :
    rms u ≤ z := by
  by_cases hj : J = 0
  · subst J
    simpa [rms] using hz
  have hJ : 0 < (J:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  rw [rms,Real.sqrt_le_iff]
  refine ⟨hz,(div_le_iff₀ hJ).mpr ?_⟩
  have h (i : Fin J) : u i ^ 2 ≤ z^2 := by
    rw [← sq_abs (u i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu i) _
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

namespace Block
variable (D : Block P J) (u : Fin J → ℝ)

private theorem integer_bound (hd : 0 < d) (hp : 0 ≤ p) :
    fourierNorm p (D.series u) ≤ P.integerConstant p * (D.n:ℝ)^p * rms u := by
  have hn : 1 ≤ (D.n:ℝ) := by exact_mod_cast D.pos
  have hn' : 0 < (D.n:ℝ) := by linarith
  have h := (weighted_energy (D.series_smooth u) (D.series_compact u)
    hd hp (Nat.le_ceil p) hn).2
  rw [fourierNorm,Real.sqrt_le_iff]
  have hv := add_nonneg (P.energyAt_nonneg 0)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (P.energyAt_nonneg ⌈p⌉₊))
  have hs : 0 ≤ (∑ j, (u j)^2) / J :=
    div_nonneg (sum_nonneg (fun j _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have ha := P.integerConstant_nonneg p
  refine ⟨mul_nonneg (mul_nonneg ha (by positivity)) (Real.sqrt_nonneg _),h.trans_eq ?_⟩
  rw [mul_pow,mul_pow,Shape.integerConstant,rms,Real.sq_sqrt (mul_nonneg (by positivity) hv),
    Real.sq_sqrt hs,D.series_energy,D.series_energy,factor,pow_zero]
  have he : (D.n:ℝ)^⌈p⌉₊ ≠ 0 := by positivity
  field_simp

theorem fourier_bound (hd : 0 < d) (hp : 0 ≤ p) :
    fourierNorm p (D.series u) ≤ P.constant p * (D.n:ℝ)^p * rms u := by
  let k : ℝ := ⌊p⌋₊
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hk' : p < k+1 := Nat.lt_floor_add_one p
  change _ ≤ (if p = k then P.integerConstant k else
      P.integerConstant (k+1) ^ (p-k) * P.integerConstant k ^ (1-(p-k))) * _ * _
  split
  · rename_i he
    rw [← he]
    exact D.integer_bound u hd hp
  rename_i he
  have hkp : k < p := lt_of_le_of_ne (Nat.floor_le hp) (Ne.symm he)
  have hθ := sub_pos.mpr hkp
  have hθ' : 0 < 1-(p-k) := by linarith
  have hi {s : ℝ} (hs : 0 ≤ s) :=
    (weighted_energy (D.series_smooth u) (D.series_compact u) hd hs
      (Nat.le_ceil s) (le_refl (1 : ℝ))).1
  have hk₁ : 0 ≤ k+1 := by positivity
  have hr : 0 ≤ rms u := Real.sqrt_nonneg _
  have hn : 0 < (D.n : ℝ) := by exact_mod_cast D.pos
  have hc (s : ℝ) := mul_nonneg (P.integerConstant_nonneg s) (Real.rpow_nonneg hn.le s)
  refine (fourier_interpolate hkp hk' (hi hk) (hi hk₁)).trans ?_
  refine (mul_le_mul (Real.rpow_le_rpow (Real.sqrt_nonneg _) (D.integer_bound u hd hk₁) hθ.le)
    (Real.rpow_le_rpow (Real.sqrt_nonneg _) (D.integer_bound u hd hk) hθ'.le)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (mul_nonneg (hc _) hr) _)).trans_eq ?_
  rw [Real.mul_rpow (hc _) hr,Real.mul_rpow (hc _) hr,mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg hr hθ.le hθ'.le,show p-k + (1-(p-k)) = 1 by ring,Real.rpow_one,
    Real.mul_rpow (P.integerConstant_nonneg _) (by positivity),
    Real.mul_rpow (P.integerConstant_nonneg _) (by positivity),mul_mul_mul_comm,
    ← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,← Real.rpow_add hn,
    show (k+1)*(p-k)+k*(1-(p-k)) = p by ring]

theorem resolution (s : ℝ) :
    (D.n:ℝ)^((d:ℝ)*s) = (J:ℝ)^s := by
  have he : (J:ℝ) = (D.n:ℝ)^d := by exact_mod_cast D.card
  rw [he,Real.rpow_natCast_mul (Nat.cast_nonneg _)]

theorem scaling (hd : 0 < d) (hs : 0 ≤ s) :
    fourierNorm (d*s) (D.series u) ≤ P.constant (d*s) * (J:ℝ)^s * rms u := by
  have h := D.fourier_bound u hd (mul_nonneg (Nat.cast_nonneg d) hs)
  rwa [D.resolution] at h

theorem scaling_max (hd : 0 < d) (hs : 0 ≤ s) {z : ℝ}
    (hz : 0 ≤ z) (hu : ∀ i, |u i| ≤ z) :
    fourierNorm (d*s) (D.series u) ≤ P.constant (d*s) * (J:ℝ)^s * z :=
  (D.scaling u hd hs).trans (mul_le_mul_of_nonneg_left (rms_le hz hu)
    (mul_nonneg (P.constant_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

end Block
end AHT.LowerBound.Bump
