import AHT.Power.Geometry

/-!
# Lemma B.14, Step 1.2

Decompose the oracle statistic exactly into its mean, its linear term
and its canonical term. The bounds of B.15 and B.16 then control the
oracle statistic simultaneously on the restricted class.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks
open scoped RealInnerProductSpace

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
  {n j : ℕ} {Q : W → Vec j} {B : ℝ}

def oracle (D : Design I X W Z) (Q : W → Vec j) (z : Fin n → Z) (i : I) :=
  quadratic (fun k => D.score i (z k) • Q (D.w (z k))) / (n*normalizer D.τ j)

theorem hoeffding (F : D.ConditionalDensity μ B)
    (hw : Instruments (μ.map D.state) (selected X Q)) (hn : 0 < n)
    (z : Fin n → Z) (i : I) :
    oracle D Q z i = ((n:ℝ)-1) / normalizer D.τ j *
      (‖projected F Q (D.eval i)‖^2 + 2 * Empirical.deviation D μ
        (instrumentWeight D Q (projected F Q (D.eval i))) z i) +
      statistic F Q (normalizer D.τ j) z (D.eval i) := by
  let m := projected F Q (D.eval i)
  let f := fun k => D.score i (z k) • Q (D.w (z k))
  let g := sampleResidual F Q z (D.eval i)
  have hh : f - g = fun _ => m := by
    funext k
    have h : g k = f k - m := by
      unfold f
      rw [D.power_score]
      rfl
    rw [Pi.sub_apply,h,sub_sub_cancel]
  have he := quadratic_expansion f g
  have he' : quadratic (fun _ : Fin n => m) = ((n:ℝ)-1) * (n*‖m‖^2) := by
    rw [quadratic,off_constant,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [hh,off_constant,he'] at he
  have hd : Empirical.deviation D μ (instrumentWeight D Q m) z i =
      (n:ℝ)⁻¹ * ⟪m,∑ k, g k⟫ := by
    have h := projected_deviation F hw z i (Set.mem_univ i) m
    rw [empirical,real_inner_smul_right] at h
    exact h.symm
  change quadratic f / _ = _ * (‖m‖^2 + 2*Empirical.deviation D μ
    (instrumentWeight D Q m) z i) + quadratic g / _
  rw [hd,sub_eq_iff_eq_add.mp he]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv]
  field_simp
  ring

theorem oracle_algebra {n j τ δ m x u : ℝ} (hn : 2 ≤ n) (hj : 0 < j)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < δ) (hm : δ ≤ m)
    (hx : |x| / m^2 ≤ 1/4) (hu : max (-u) 0 ≤ 1/8 * (n*δ^2 / √j)) :
    1/8 * (n*m^2 / √j) ≤ (n-1)/(τ*(1-τ)*√j) * (m^2+2*x) + u := by
  have hm' := hd.trans_le hm
  have hn' : 0 ≤ n := by linarith
  have hh := (div_le_iff₀ (by positivity : 0 < m^2)).mp hx
  have hx' : m^2/2 ≤ m^2+2*x := by linarith [neg_le_abs x]
  have hτ' := mul_pos hτ.1 (sub_pos.mpr hτ.2)
  have hj' := sqrt_pos_of_pos hj
  have hn₂ : n/2/√j ≤ (n-1)/(τ*(1-τ)*√j) := by
    have h₁ : τ*(1-τ) ≤ 1 := by nlinarith [sq_nonneg (τ-1/2)]
    exact div_le_div₀ (by linarith) (by linarith) (by positivity)
      (mul_le_of_le_one_left hj'.le h₁)
  have hn₁ : 0 ≤ n-1 := by linarith
  have h₁ := mul_le_mul hn₂ hx' (by positivity) (by positivity)
  have h₂ : -u ≤ 1/8 * (n*m^2/√j) :=
    ((le_max_left _ _).trans hu).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd.le hm _) hn') hj'.le) (by norm_num))
  have he : n/2/√j * (m^2/2) = 1/4 * (n*m^2/√j) := by ring
  linarith only [h₁,h₂,he]

theorem oracle_lower (F : D.ConditionalDensity μ B)
    (hw : Instruments (μ.map D.state) (selected X Q)) (hn : 2 ≤ n) (hj : 1 ≤ j)
    {δ : ℝ} (hd : 0 < δ) {S : Set I} (hsep : ∀ i ∈ S, δ ≤ ‖projected F Q (D.eval i)‖)
    {z : Fin n → Z} (hl : z ∈ (linearFailure F S Q n)ᶜ)
    (hu : z ∈ canonicalEvent F S Q n (1/8 * (n*δ^2/√j))) :
    ∀ i ∈ S, 1/8 * (n*‖projected F Q (D.eval i)‖^2 / √j) ≤ oracle D Q z i := by
  intro i hi
  rw [hoeffding F hw (by omega) z i]
  exact oracle_algebra (by exact_mod_cast hn) (by exact_mod_cast (show 0 < j from hj))
    D.level hd (hsep i hi) (le_of_not_gt fun hx => hl ⟨i,hi,hx⟩) (hu i hi)

end
end AHT.Power
