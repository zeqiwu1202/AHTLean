import AHT.External.Bracketing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The conditional sample calculation in B.7. The external estimates
are for the empirical process, while the proof needs unscaled sums. -/
open MeasureTheory Real Set
noncomputable section
namespace AHT.Empirical
universe u v

def cutoff (m : ℝ) := (2 * √m)⁻¹

theorem cutoff_mem {m : ℝ} (hm : 1 ≤ m) : cutoff m ∈ Ioc (0:ℝ) (1/2) := by
  have h : 1 ≤ √m := Real.one_le_sqrt.mpr hm
  unfold cutoff
  exact ⟨by positivity, by rw [← one_div]; gcongr; linarith⟩

theorem cutoff_mul {m : ℝ} (hm : 0 < m) : √m * cutoff m = 1/2 := by
  unfold cutoff
  field_simp

theorem entropy_integral {q L a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hq : q < 1) (hl : 0 ≤ L) :
    (∫ x in Ioc a 1, L * x ^ (-q)) ≤ L / (1-q) := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le ha',
    integral_rpow (Or.inl (by linarith)), Real.one_rpow, neg_add_eq_sub, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hl
    (sub_le_self _ (Real.rpow_nonneg ha.le _))) (sub_nonneg.mpr hq.le)

theorem critical_integral {m L : ℝ} (hm : 1 ≤ m) (hl : 0 ≤ L) :
    (∫ x in Ioc (cutoff m) 1, L * x ^ (-(1:ℝ))) ≤ L * (1 + log m) := by
  have h := cutoff_mem hm
  have hm' : 0 < m := by linarith
  simp_rw [Real.rpow_neg_one]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (h.2.trans (by norm_num)),
    integral_inv_of_pos h.1 zero_lt_one, cutoff, one_div, inv_inv, log_mul (by norm_num)
      (by positivity), log_sqrt hm'.le]
  apply mul_le_mul_of_nonneg_left _ hl
  linarith [log_nonneg hm, log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

private theorem rough_exponent {m q : ℝ} (hm : 1 ≤ m) (hq : 1 < q) :
    (m^((q-1)/(2*(q+1))) + 1 + (√m)⁻¹) * √m ≤ 3 * m^(q/(q+1)) := by
  have ht : 0 < m := by linarith
  have he : 0 < (q-1)/(2*(q+1)) := div_pos (by linarith) (by linarith)
  have hs := Real.one_le_sqrt.mpr hm
  have h := Real.one_le_rpow hm he.le
  have hi : (√m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  calc
    _ ≤ (3 * m^((q-1)/(2*(q+1)))) * √m :=
      mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
    _ = _ := by
      rw [mul_assoc, sqrt_eq_rpow, ← rpow_add ht]
      have ha : q + 1 ≠ 0 := by linarith
      rw [show (q-1)/(2*(q+1)) + 1/2 = q/(q+1) by field_simp; ring]

private theorem uncenter {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : I → Ω → ℝ}
    (hf : ∀ i, ∫ z, f i z ∂μ = 0) {n : ℕ} (hn : 0 < n) {b : ℝ}
    (h : expectedProcess μ f n ≤ b) :
    (∫ x, supSum f n x ∂iid μ n) ≤ b * √(n:ℝ) := by
  have he : center μ f = f := by
    funext i z
    simp [center, hf]
  rw [expectedProcess, he] at h
  exact (div_le_iff₀ (by positivity)).mp h

theorem han_rough {q L : ℝ} (han : HanOne.{u,v} q L) (hq : 1 < q) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (I : Type v) [Countable I] [Nonempty I] (f : I → Ω → ℝ),
      (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ 1) → (∀ i, ∫ z, f i z ∂μ = 0) →
      (∀ ε : ℝ, 0 < ε → bracketBound μ f 1 ε (L * ε^(-q))) →
      ∀ n : ℕ, 0 < n → (∫ x, supSum f n x ∂iid μ n) ≤ C * (n:ℝ)^(q/(q+1)) := by
  obtain ⟨K, hk, h⟩ := han hq hl
  refine ⟨K*3, by positivity, ?_⟩
  intro Ω _ μ _ I _ _ f hm hb hz he n hn
  apply (uncenter hz hn (h Ω μ I f hm hb (han_entropy he) n hn)).trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rough_exponent (by exact_mod_cast hn) hq) hk.le


def correction (q m : ℝ) := if q = 1 then 1 + log m else 1

theorem han_smooth {q L : ℝ} (han : VanDerVaartWellner.{u,v}) (hq : 0 ≤ q) (hq' : q ≤ 1) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (I : Type v) [Countable I] [Nonempty I] (f : I → Ω → ℝ),
      (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ 1) → (∀ i, ∫ z, f i z ∂μ = 0) →
      (∀ ε ∈ Ioc (0:ℝ) 1, bracketBound μ f 2 ε (L * ε^(-2*q))) →
      ∀ n : ℕ, 0 < n → (∫ x, supSum f n x ∂iid μ n) ≤ C * correction q n * √(n:ℝ) := by
  obtain ⟨K, hk, h⟩ := han_two han
  let R := if q = 1 then √L else √L / (1-q)
  have hl' : 0 ≤ L := zero_le_one.trans hl
  have hr : 0 ≤ R := by
    unfold R
    split
    · exact sqrt_nonneg _
    · exact div_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hq')
  refine ⟨K * (1+R), by positivity, ?_⟩
  intro Ω _ μ _ I _ _ f hm hb hz he n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hγ := cutoff_mem hn'
  let U (x : ℝ) := √L * x^(-q)
  have hu : IntegrableOn U (Ioc (cutoff n) 1) volume := by
    have hc : ContinuousOn U (Icc (cutoff n) 1) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx =>
        Or.inl (hγ.1.trans_le hx.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu' (ε : ℝ) (hε : ε ∈ Ioc (cutoff n) 1) : 1 ≤ U ε :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hl)
      (one_le_rpow_of_pos_of_le_one_of_nonpos (hγ.1.trans hε.1) hε.2 (neg_nonpos.mpr hq))
  have he' (ε : ℝ) (hε : ε ∈ Ioc (cutoff n) 1) : bracketBound μ f 2 ε ((U ε)^2) := by
    have hp := hγ.1.trans hε.1
    unfold U
    rw [mul_pow, sq_sqrt hl', ← Real.rpow_mul_natCast hp.le]
    convert he ε ⟨hp, hε.2⟩ using 2
    push_cast
    ring_nf
  apply (uncenter hz hn (h Ω μ I f hm hb _ hγ U hu hu' he' n hn)).trans
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  rw [cutoff_mul (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  unfold U correction R
  split
  · next hq1 =>
    subst q
    linarith [critical_integral hn' (sqrt_nonneg L), log_nonneg hn']
  · next hq1 =>
    linarith [entropy_integral hγ.1 (hγ.2.trans (by norm_num : (1:ℝ)/2 ≤ 1))
      (lt_of_le_of_ne hq' hq1) (sqrt_nonneg L)]

end AHT.Empirical
