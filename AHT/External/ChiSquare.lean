import AHT.Size.ChiSum

/-! Published scalar inputs and the finite-sample form used by the RES proof. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set AHT.Size
namespace AHT.External

/-- Laurent and Massart (2000), Lemma 1, equations (4.3) and (4.4). -/
def LaurentMassart : Prop :=
  ∀ k : ℕ, 0 < k → ∀ x : ℝ, 0 < x →
    (GammaLaw.law √(k : ℝ)).real {z | 2 * √(k * x) + 2*x ≤ z-k} ≤ exp (-x) ∧
    (GammaLaw.law √(k : ℝ)).real {z | z-k ≤ -(2 * √(k*x))} ≤ exp (-x)

/-- Classical iid Berry–Esseen, fixed summand distribution. Its finite
third absolute moment and variance may enter C. The first and second
raw moments are m and m²+v. -/
def BerryEsseen : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (m v : ℝ), 0 < v →
    Integrable (fun x : ℝ => x^3) μ → (∫ x, x ∂μ) = m → (∫ x, x^2 ∂μ) = m^2 + v →
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ x : ℝ,
      |(GammaLaw.sumLaw k μ).real (Iic x) -
        (gaussianReal 0 1).real (Iic ((x-k*m)/√(v*k)))| ≤ C/√(k : ℝ)

/-- B.12. The chi-square comparison is derived from the iid input. -/
theorem BerryEsseen.chi (be : BerryEsseen) :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ℝ,
    |(GammaLaw.law √(k : ℝ)).real (Iic x) -
      (gaussianReal 0 1).real (Iic ((x-k)/√(2*k)))| ≤ C/√(k : ℝ) := by
  obtain ⟨h₃,h₁,h₂⟩ := GammaLaw.moments
  obtain ⟨C,hC,H⟩ := be GammaLaw.unitChi 1 2 (by norm_num) h₃ h₁ (by rw [h₂]; norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  intro x
  simpa only [GammaLaw.sum_chi hk,mul_one] using H k hk x

theorem tails (lm : LaurentMassart) (be : BerryEsseen) : ∃ b, Tails b := by
  obtain ⟨C,hC,h⟩ := be.chi
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  let b := max C (√(m:ℝ))
  refine ⟨b,hC.le.trans (le_max_left ..),?_,?_,?_⟩
  · intro k hk x hx
    haveI := GammaLaw.probability (by positivity : 0 < √(k:ℝ))
    refine le_trans ?_ (lm k hk x hx).1
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change 2 * √(k * x) + 2*x < z-k at hz
    exact hz.le
  · intro k hk
    have hl := (lm k hk 1 one_pos).2
    rw [mul_one] at hl
    haveI := GammaLaw.probability (by positivity : 0 < √(k:ℝ))
    apply le_trans _ hl
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change z ≤ _ at hz
    change z - _ ≤ _
    linarith
  intro k hk t
  have hs : 0 < √(k:ℝ) := by positivity
  haveI := GammaLaw.probability hs
  by_cases hkm : m ≤ k
  · have he : {x : ℝ | (x-k)/√(k:ℝ) ≤ t} = Iic (t*√(k:ℝ)+k) := by
      ext x
      simp only [mem_setOf_eq,mem_Iic,div_le_iff₀ hs,sub_le_iff_le_add]
    have ht := hm k hkm (t*√(k:ℝ)+k)
    rw [add_sub_cancel_right,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_div_mul_right _ _ hs.ne'] at ht
    rw [he]
    exact ht.trans (div_le_div_of_nonneg_right (le_max_left ..) hs.le)
  · have hb : √(k:ℝ) ≤ b :=
      (sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge hkm))).trans (le_max_right ..)
    refine le_trans ?_ ((one_le_div hs).mpr hb)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

end AHT.External
