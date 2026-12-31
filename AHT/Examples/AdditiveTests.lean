import AHT.Examples.Geometry
import AHT.Examples.AdditiveSeparation

/-! # Constructing smooth additive tests on an open rectangle -/

open Finset MeasureTheory ProbabilityTheory Real AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Additive
open Bump

variable {n : ℕ} {J : Fin n → Set ℝ}

abbrev rectangle (J : Fin n → Set ℝ) := Set.univ.pi J

theorem scale_volume (hf : ∀ i, 0 < volume.real (J i)) :
    volume.restrict (rectangle J) =
      ENNReal.ofReal (∏ i, volume.real (J i)) •
      Measure.pi (fun i => Uniform.law volume (J i)) := by
  let ν := fun i => Uniform.law volume (J i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => Uniform.probability (hf i)
  letI : ∀ i, IsFiniteMeasure (volume.restrict (J i)) := fun i =>
    ⟨by rw [Measure.restrict_apply_univ]; exact (ENNReal.toReal_pos_iff.mp (hf i)).2⟩
  rw [volume_pi,rectangle,Measure.restrict_pi_pi,ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (hf i).le)]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h := ENNReal.toReal_pos_iff.mp (hf i)
  rw [Measure.real_def,ENNReal.ofReal_toReal h.2.ne,Uniform.law,Measure.smul_apply,
    smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h.1.ne' h.2.ne,one_mul]

theorem tests (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty)
    (hf : ∀ i, 0 < volume.real (J i)) :
    let P := Measure.pi (fun i => Uniform.law volume (J i))
    ∃ ψ : Fin n → ℝ → ℝ, (∀ i, Measurable (ψ i)) ∧
      (∀ i, (∫ x, ψ i (x i) ∂P) = 0) ∧ (∀ i, 0 < ∫ x, |ψ i (x i)| ∂P) ∧
      ContDiff ℝ ∞ (tensor ψ) ∧ HasCompactSupport (tensor ψ) ∧
      tsupport (tensor ψ) ⊆ rectangle J := by
  let ν := fun i => Uniform.law volume (J i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => Uniform.probability (hf i)
  intro P
  choose ψ hd hc hs h0 hp using fun i =>
    centered volume (ho i) (hne i) (l := ContinuousLinearMap.id ℝ ℝ) (u := 1) rfl
  have hm (i : Fin n) := (hd i).continuous.measurable
  have he (i : Fin n) (f : ℝ → ℝ) (h : Measurable f) :
      (∫ x, f (x i) ∂P) = (∫ x in J i, f x) / volume.real (J i) := by
    have hh : P.map (Function.eval i) = ν i := (measurePreserving_eval ν i).map_eq
    have ha := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
      h.aestronglyMeasurable
    rw [hh] at ha
    rw [← ha]
    unfold ν Uniform.law
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, Measure.real_def, div_eq_inv_mul]
  let S := rectangle (fun i => tsupport (ψ i))
  have hS : IsCompact S := isCompact_univ_pi hc
  have ht : Function.support (tensor ψ) ⊆ S := by
    intro x hx
    rw [show S = Set.univ.pi (fun i => tsupport (ψ i)) from rfl,Set.mem_univ_pi]
    intro i
    by_contra h
    apply hx
    exact prod_eq_zero (mem_univ i) (image_eq_zero_of_notMem_tsupport h)
  refine ⟨ψ,hm,?_,?_,?_,HasCompactSupport.of_support_subset_isCompact hS ht,
    (closure_minimal ht hS.isClosed).trans (Set.pi_mono fun i _ => hs i)⟩
  · intro i
    rw [he i _ (hm i),h0,zero_div]
  · intro i
    rw [he i (fun x => |ψ i x|) ((hd i).continuous.abs.measurable)]
    exact div_pos (hp i) (hf i)
  exact contDiff_prod (f := fun i (x : Point n) => ψ i (x i)) fun i _ => (hd i).comp (contDiff_apply ℝ ℝ i)

variable {B : ℝ} {R : Type*} [Fintype R]

theorem clamp (ho : ∀ i, IsOpen (J i)) {z : Point n} (hz : z ∈ rectangle J)
    {φ : Candidates (Point n) B} {a : ℝ} {f : R → Point n → ℝ} {s : R → Finset (Fin n)}
    (hd : ∀ k, Depends (f k) (s k)) (he : ∀ x ∈ rectangle J, φ.val x = sumBlocks a f x) :
    ∃ (φ' : Candidates (Point n) B) (f' : R → Point n → ℝ),
      (∀ k, Depends (f' k) (s k)) ∧ φ'.val = sumBlocks a f' ∧
      ∀ x ∈ rectangle J, φ'.val x = φ.val x := by
  classical
  let F := fun (x : Point n) i => if x i ∈ J i then x i else z i
  have hm : Measurable F := measurable_pi_lambda _ fun i =>
    Measurable.ite ((measurable_pi_apply i) (ho i).measurableSet)
      (measurable_pi_apply i) measurable_const
  have hi (x : Point n) : F x ∈ rectangle J := by
    rw [rectangle,Set.mem_univ_pi]
    intro i
    unfold F
    split
    · assumption
    exact (Set.mem_univ_pi.mp hz) i
  let g := fun k => f k ∘ F
  refine ⟨⟨φ.val ∘ F,φ.property.1.comp hm,fun x => φ.property.2 _⟩,g,?_,?_,?_⟩
  · intro k x y h
    apply hd k
    intro i hi'
    simp only [F,h i hi']
  · funext x
    exact he _ (hi x)
  · intro x hx
    have h : F x = x := by funext i; exact if_pos (Set.mem_univ_pi.mp hx i)
    exact congrArg φ.val h

end AHT.Examples.Additive
