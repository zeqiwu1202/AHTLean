import AHT.Applications.Design.Prices

/-! Mean and median equations at every fixed value of the instruments
and the remaining independent draws. The parameter interval is only
restricted by membership in the maintained function class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Prices

theorem centered (v : ℝ≥0) :
    (gaussianReal 1 v).map (fun x => 1-x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_sub,sub_self]

theorem conditional_mean (v : ℝ≥0) (z r : ℝ) :
    (∫ u, 10 * ∫ η in 0..(1/10:ℝ), u - r*swing (price z u η) ∂volume ∂gaussianReal 0 v) = 0 := by
  have he (u : ℝ) : 10 * (∫ η in 0..(1/10:ℝ), u-r*swing (price z u η)) = u := by
    simp_rw [translate]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; unfold swing; fun_prop),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      mean_wave,smul_eq_mul]
    ring
  simp_rw [he,integral_id_gaussianReal]

theorem conditional_median {v : ℝ≥0} (hv : v ≠ 0) (z r : ℝ) :
    10 * (∫ u, ∫ η in 0..(1/10:ℝ), hit u (r*swing (price z u η)) ∂volume ∂gaussianReal 0 v) =
      1/2 := by
  letI := noAtoms_gaussianReal (μ := 0) hv
  let ν := volume.restrict (Ioc (0:ℝ) (1/10))
  have he (u : ℝ) : (∫ η in 0..(1/10:ℝ), hit u (r*swing (price z u η))) =
      ∫ η, hit u (r*swing (2*η)) ∂ν := by
    simp_rw [translate]
    rw [shift (base z u) (fun t => hit u (r*t)),intervalIntegral.integral_of_le (by norm_num)]
  have hr (f : ℝ → ℝ) : (∫ y, f (-(r*swing (2*y))) ∂ν) = ∫ y, f (r*swing (2*y)) ∂ν := by
    have h := reflect (fun t => f (r*t))
    simp only [mul_neg,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/10)] at h
    exact h
  simp_rw [he]
  rw [hit_half (normal_reflected v) (g := fun y => r*swing (2*y))
    (by unfold swing; fun_prop) hr]
  unfold ν
  rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter,volume_real_Ioc]
  norm_num

variable {X : Type} (p h : X → ℝ) (x : ℝ → ℝ → X)

def perturbed (r : ℝ) (a : X) := h a + r*swing (p a)

def admissible (v : ℝ≥0) (q : ℝ) (x : ℝ → ℝ → X) (f : X → ℝ) :=
  (∫ u, 10 * ∫ η in 0..(1/10:ℝ), q-f (x u η) ∂volume ∂gaussianReal 0 v) = 0 ∧
  10 * (∫ u, ∫ η in 0..(1/10:ℝ), hit q (f (x u η)) ∂volume ∂gaussianReal 0 v) = 1/2

theorem identified {v : ℝ≥0} (hv : v ≠ 0) {z q : ℝ}
    (hp : ∀ u η, p (x u η) = price z u η) (hh : ∀ u η, h (x u η) = q-u) (r : ℝ) :
    admissible v q x (perturbed p h r) := by
  unfold admissible perturbed
  have he (u a : ℝ) : hit q (q-u+a) = hit u a := by
    simp only [hit,show q ≤ q-u+a ↔ u ≤ a by constructor <;> intro hi <;> linarith]
  simp_rw [hp,hh,show ∀ u a : ℝ, q-(q-u+a) = u-a by intros; ring,he]
  exact ⟨conditional_mean v z r,conditional_median hv z r⟩

theorem distinct {z : ℝ} (hp : ∀ u η, p (x u η) = price z u η)
    {r s : ℝ} (hrs : r ≠ s) (u : ℝ) :
    0 < ∫ η in 0..(1/10:ℝ), |perturbed p h r (x u η)-perturbed p h s (x u η)| := by
  simp_rw [perturbed,hp,translate,add_sub_add_left_eq_sub]
  exact separation hrs _

theorem continuum {z : ℝ} (hp : ∀ u η, p (x u η) = price z u η) :
    Function.Injective (perturbed p h) := by
  intro r s he
  by_contra hrs
  have hh := distinct p h x hp hrs 0
  simp [he] at hh

end Prices
end AHT.Applications.Design
