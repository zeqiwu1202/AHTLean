import AHT.Examples.Localization
import AHT.Examples.LocalGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! # Passing from Fourier representations to a single fixed ball

B is the full-space normed function space. D is the normed space on
[1/2,1]. The input records the change of variables, inversion formula
and operators needed to relate these two spaces. It contains no entropy
or rate estimate on the family of localized links.
-/

open Real MeasureTheory Module AHT.Power
noncomputable section
namespace AHT.Examples.SingleIndex
open Dyadic Fourier

variable {X B D Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {δ p γ K R C σ : ℝ} {n : ℕ} {β : Fin n → ℝ}

def frequency (a : X → ℂ →L[ℝ] B) (F : X → ℂ) (δ : ℝ) (x : X) := a (δ • x) (F x)

theorem atom_bound {a : X → ℂ →L[ℝ] B} (ha : ContDiff ℝ 1 a) (h0 : a 0 = 0)
    (hk : ∀ y, ‖y‖ ≤ 1 → ‖fderiv ℝ a y‖ ≤ K) (hd : 0 < δ)
    (F : X → ℂ) (x : X) (hx : δ * ‖x‖ ≤ 1) :
    ‖frequency a F δ x‖ ≤ K * (δ * ‖x‖ * ‖F x‖) := by
  have h := (convex_closedBall (0:X) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => ha.differentiable one_ne_zero y)
    (fun y hy => hk y (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy))
    (x := 0) (y := δ • x) (by simp)
    (by simpa only [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_eq_abs,
      abs_of_pos hd] using hx)
  rw [h0,sub_zero,sub_zero,norm_smul,norm_eq_abs,abs_of_pos hd] at h
  rw [← mul_assoc K]
  exact (a (δ • x)).le_of_opNorm_le h (F x)

variable [MeasurableSpace X] [FiniteDimensional ℝ X] [BorelSpace X]
  [MeasurableSpace Z] {μ : Measure X} [μ.IsAddHaarMeasure] {ν : Measure Z}
  [IsProbabilityMeasure ν] {ev : D →ₗ[ℝ] Half → ℝ} {f : ℝ → ℝ}

/-- Data at one endpoint and one scale. The atom map takes a frequency
and complex coefficient to the real localized exponential increment.
cut acts on the rescaled high frequencies. The averaging operator acts
on every h in B. -/
structure SobolevInput (μ : Measure X) (ν : Measure Z) (B : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] (ev : D →ₗ[ℝ] Half → ℝ)
    (p K R σ δ : ℝ) (β : Fin n → ℝ) (f : ℝ → ℝ) where
  φ : (Fin n → ℝ) → ℝ
  repr : ∀ x, (∀ i, |x i| ≤ 1) → φ x = f (index β x)
  χ : (Fin n → ℝ) → ℝ
  cutoff_one : ∀ z, (∀ i, |z i| ≤ 3/2) → χ z = 1
  E : Z → Fin n → ℝ
  orth : ∀ᵐ y ∂ν, index β (E y) = 0 ∧ ∀ i, |E y i| ≤ 1/2
  value : B → (Fin n → ℝ) → ℝ
  F : X → ℂ
  meas : AEStronglyMeasurable F μ
  integrable : Integrable (energy p F) μ
  ball : (∫ x, energy p F x ∂μ) ≤ R^2
  u : B
  change : ‖u‖^2 = scaled μ p δ F
  cut : B →L[ℝ] B
  cut_le : ‖cut‖ ≤ K
  a : X → ℂ →L[ℝ] B
  zero : a 0 = 0
  smooth : ContDiff ℝ 1 a
  derivative : ∀ y, ‖y‖ ≤ 1 → ‖fderiv ℝ a y‖ ≤ K
  inversion : value (cut u + lowPart μ δ (frequency a F δ)) = cutoff φ χ β σ δ
  projection : B →L[ℝ] D
  projection_le : ‖projection‖ ≤ K
  averaging_eq : ∀ h s, ev (projection h) s = ∫ y, value h (shift β σ s (E y)) ∂ν

theorem representation (hp : 0 ≤ p) (hg : 0 < γ) (hγ : γ < p - (finrank ℝ X : ℝ)/2)
    (hg1 : γ ≤ 1) (hd : 0 < δ) (h1 : δ ≤ 1) (hr : 0 ≤ R) (hk : 0 ≤ K)
    (hb : UnitOne β) (hσ : |σ| = 1) (S : SobolevInput μ ν B ev p K R σ δ β f) :
    ∃ d : D, ‖d‖ ≤ K * localConstant μ p γ R K * δ^γ ∧
      ∀ s : Half, ev d s = f (σ * (1 - δ * s)) - f σ := by
  let g := S.cut S.u + lowPart μ δ (frequency S.a S.F δ)
  have h : ‖g‖ ≤ localConstant μ p γ R K * δ^γ :=
    local_norm hp hg hγ hg1 hd h1 hr hk S.meas S.integrable S.ball S.change S.cut_le
      (atom_bound S.smooth S.zero S.derivative hd S.F)
  refine ⟨S.projection g,?_,?_⟩
  · rw [mul_assoc]
    exact (S.projection.le_of_opNorm_le S.projection_le g).trans
      (mul_le_mul_of_nonneg_left h hk)
  · intro s
    unfold g
    rw [S.averaging_eq,S.inversion]
    exact averaging hb hσ hd.le h1 S.orth S.cutoff_one S.repr s

def ball (ev : D →ₗ[ℝ] Half → ℝ) (r : ℝ) : Set (Half → ℝ) :=
  {h | ∃ d : D, ‖d‖ ≤ r ∧ ev d = h}

theorem local_entropy {P : Type*} {β : P → Fin n → ℝ} {f : P → ℝ → ℝ} {A : ℝ}
    (hp : 0 < p) (hg : 0 < γ) (hγ : γ < p - (finrank ℝ X : ℝ)/2)
    (hg1 : γ ≤ 1) (hr : 0 ≤ R) (hk : 0 ≤ K) (hc : 0 < C)
    (hb : ∀ i, UnitOne (β i)) (hσ : |σ| = 1)
    (data : ∀ i j, SobolevInput μ ν B ev p K R σ (eta j) (β i) (f i))
    (he : entropy (ball ev (K * localConstant μ p γ R K / (2*C))) A (1/p)) :
    Local (along f σ) C γ A (1/p) := by
  intro j
  apply entropy_mono he
  rintro _ ⟨i,rfl⟩
  obtain ⟨d,hd,h⟩ := representation hp.le hg hγ hg1 (eta_pos j) (eta_le_one j)
    hr hk (hb i) hσ (data i j)
  have hη := eta_pos j
  have hr' : 0 < radius C γ j := by unfold radius; positivity
  refine ⟨(radius C γ j)⁻¹ • d,?_,?_⟩
  · rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hr'),inv_mul_eq_div,div_le_iff₀ hr']
    apply hd.trans
    unfold radius
    exact le_of_eq (by field_simp)
  · funext s
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,h,piece,along,sub_zero,mul_one,
      inv_mul_eq_div]

theorem entropy_of_sobolev {P W : Type*} [Nonempty P] [MeasurableSpace W]
    {x : W → Fin n → ℝ} {β : P → Fin n → ℝ} {f : P → ℝ → ℝ} {A : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hg : 0 < γ) (hγ : γ < p - (finrank ℝ X : ℝ)/2)
    (hg1 : γ ≤ 1) (hr : 0 ≤ R) (hk : 0 ≤ K) (hc : 0 < C) (ha : 0 ≤ A)
    (hb : ∀ i, UnitOne (β i)) (hx : ∀ z i, |x z i| ≤ 1)
    (hf : Holder f C γ) (hF : ∀ i t, |t| ≤ 1 → |f i t| ≤ C)
    (hm : ∀ i, Measurable (fun z => f i (index (β i) (x z))))
    (data : ∀ i j σ, |σ| = 1 → SobolevInput μ ν B ev p K R σ (eta j) (β i) (f i))
    (he : entropy (ball ev (K * localConstant μ p γ R K / (2*C))) A (1/p)) :
    entropy (Set.range fun i z => f i (index (β i) (x z)))
      (directionCost n C γ (1/p) + 2 * oneSide A C γ (1/p)) (1/p) :=
  entropy_index hn hc hg (by positivity) ha hb hx hf hF
    (fun σ hσ => local_entropy hp hg hγ hg1 hr hk hc hb hσ (fun i j => data i j σ hσ) he) hm

end AHT.Examples.SingleIndex
