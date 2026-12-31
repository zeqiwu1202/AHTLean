import AHT.Applications.Design.Utility

/-! Bounds on marginal perceived quality for both perturbations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Utility
variable {σ c : ℝ}

theorem compare (q σ p : ℝ) : 0 < fast q σ p ∧ fast q σ p ≤ slow q σ p ∧ slow q σ p ≤ 1 := by
  unfold fast slow
  refine ⟨exp_pos _,?_,inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((p-q)/σ)])⟩
  rw [neg_mul,exp_neg]
  apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
  nlinarith [add_one_le_exp (8*((p-q)/σ)^2),sq_nonneg ((p-q)/σ)]

theorem slower {q p : ℝ} (hσ : 0 < σ) (hp : p ≠ q) : fast q σ p < slow q σ p := by
  rw [fast,slow,neg_mul,exp_neg]
  apply (inv_lt_inv₀ (exp_pos _) (by positivity)).mpr
  nlinarith [add_one_le_exp (8*((p-q)/σ)^2),
    sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hp) hσ.ne')]

theorem tails (q : ℝ) (hσ : 0 < σ) {ε : ℝ} (he : 0 < ε) :
    ∃ R > (0:ℝ), ∀ p : ℝ, R < |p-q| → fast q σ p < ε ∧ slow q σ p < ε := by
  refine ⟨√(ε⁻¹) * σ,by positivity,?_⟩
  intro p hp
  have h : √(ε⁻¹) < |(p-q)/σ| := by
    rw [abs_div,abs_of_pos hσ,lt_div_iff₀ hσ]
    exact hp
  have hm : ε⁻¹ < ((p-q)/σ)^2 := by
    nlinarith [sq_sqrt (show 0 ≤ ε⁻¹ by positivity),sq_abs ((p-q)/σ),sqrt_nonneg (ε⁻¹)]
  have ht : slow q σ p < ε := by
    rw [slow,inv_lt_comm₀ (by positivity) he]
    nlinarith [sq_nonneg ((p-q)/σ)]
  exact ⟨(compare q σ p).2.1.trans_lt ht,ht⟩

def Shape (q : ℝ) (Δ : ℝ → ℝ) :=
  StrictAnti Δ ∧ deriv Δ q = -1 ∧ ∀ c : ℝ, 0 ≤ c →
    (∀ p : ℝ, 0 ≤ deriv (fun y => -c * Δ y) p ∧ deriv (fun y => -c * Δ y) p ≤ c) ∧
    deriv (fun y => -c * Δ y) q = c ∧ Monotone (fun y => -c * Δ y)

theorem of_curve {Δ a : ℝ → ℝ} {q : ℝ} (h : ∀ x : ℝ, HasDerivAt Δ (-a x) x)
    (hq : a q = 1) (ha : ∀ p, 0 < a p ∧ a p ≤ 1) : Shape q Δ := by
  have hm : StrictAnti Δ := strictAnti_of_deriv_neg fun x =>
    (h x).deriv.trans_lt (neg_neg_of_pos (ha x).1)
  refine ⟨hm,by rw [(h q).deriv,hq],?_⟩
  intro c hc
  refine ⟨fun p => ?_,?_,fun _ _ hxy => mul_le_mul_of_nonpos_left (hm.antitone hxy)
    (neg_nonpos.mpr hc)⟩
  · rw [((h p).const_mul (-c)).deriv,neg_mul_neg]
    exact ⟨mul_nonneg hc (ha p).1.le,mul_le_of_le_one_right hc (ha p).2⟩
  · rw [((h q).const_mul (-c)).deriv,hq,neg_mul_neg,mul_one]

theorem shape (q : ℝ) (hσ : 0 < σ) : Shape q (arctanShift q σ) ∧ Shape q (normalShift q σ) := by
  refine ⟨of_curve (fun x => arctan_deriv q x hσ) (by simp [slow]) fun p => ?_,
    of_curve (fun x => normal_deriv q x hσ) (by simp [fast]) fun p => ?_⟩
  · obtain ⟨a,b,c⟩ := compare q σ p
    exact ⟨a.trans_le b,c⟩
  · obtain ⟨a,b,c⟩ := compare q σ p
    exact ⟨a,b.trans c⟩

theorem total {Δ : ℝ → ℝ} {p d : ℝ} (h : HasDerivAt Δ d p) (α c : ℝ) :
    HasDerivAt (fun y => α*y-c*Δ y) (α-c*d) p := by
  simpa only [mul_one] using (((hasDerivAt_id' p).const_mul α).sub (h.const_mul c))

end Utility
end AHT.Applications.Design
