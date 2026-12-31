import AHT.Size.Bessel
import AHT.Size.PairBound

/-! # The coupled pair kernel on the NPQIV design -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

open Coupling

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design H X W Z} {P : Measure Z} [IsProbabilityMeasure P]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] {z : W → V} {G J : ℝ}

def centeredBool (τ : ℝ) (a : Bool) := (if a then (1:ℝ) else 0) - τ

theorem bool_bound {τ : ℝ} (ht : τ ∈ Ioo (0 : ℝ) 1) (a : Bool) : |centeredBool τ a| ≤ 1 := by
  obtain ⟨hl, hu⟩ := ht
  cases a <;> simp only [centeredBool, Bool.false_eq_true, if_true, if_false, abs_le] <;>
    constructor <;> linarith

theorem bool_score (h : H) (ω : Z) : centeredBool D.τ (hit D h ω) = D.score h ω := by
  by_cases hz : D.Y ω ≤ D.eval h (D.x ω) <;>
    simp [centeredBool, hit, Design.score, Design.below, hz]

def coupledObservation (D : Design H X W Z) (z : W → V) (h : H) (p : W → ℝ) (ω : Z × ℝ) :
    PairKernel.Obs V :=
  (z (D.w ω.1), D.score h ω.1, centeredBool D.τ (star D.w (hit D h) p D.τ ω))

def coupledSample (D : Design H X W Z) (z : W → V) (h : H) (p : W → ℝ)
    {n : ℕ} (i : Fin n) (ω : Fin n → Z × ℝ) : PairKernel.Obs V :=
  coupledObservation D z h p (ω i)

theorem integral_eval {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin n) {f : A → ℝ} (hf : Measurable f) :
    (∫ ω, f (ω i) ∂Measure.pi (fun _ : Fin n => μ)) = ∫ x, f x ∂μ := by
  have he := measurePreserving_eval (fun _ : Fin n => μ) i
  have hi := integral_map he.measurable.aemeasurable (hf.aestronglyMeasurable
    (μ := (Measure.pi (fun _ : Fin n => μ)).map (Function.eval i)))
  rw [he.map_eq] at hi
  exact hi.symm

theorem integral_observe {n : ℕ} (i : Fin n) {f : Z → ℝ} (hf : Measurable f) :
    (∫ ω, f (ω i).1 ∂extension P n) = ∫ x, f x ∂P := by
  have he := evaluation (P := P) i
  have hi := integral_map he.measurable.aemeasurable (hf.aestronglyMeasurable
    (μ := (extension P n).map (fun ω => (ω i).1)))
  rw [he.map_eq] at hi
  exact hi.symm

namespace Projected

variable {p : W → ℝ} {h hₙ : H}

omit [IsProbabilityMeasure P] [BorelSpace V] [SecondCountableTopology V] in
theorem coupled_meas (a : Projected D P z G J) (hc : Conditional P D.w (hit D hₙ) p) :
    Measurable (coupledObservation D z hₙ p) := by
  have hb : Measurable (centeredBool D.τ) := measurable_of_finite _
  exact ((a.meas.comp D.w_meas).comp measurable_fst).prodMk
    (((D.score_meas hₙ).comp measurable_fst).prodMk (hb.comp (hc.star_meas D.τ)))

theorem aux_moment (a : Projected D P z G J) (hc : Conditional P D.w (hit D hₙ) p)
    (hz : D.moment P h = 0) (u : V) :
    (∫ ω, (coupledObservation D z hₙ p ω).2.2 * ⟪u,(coupledObservation D z hₙ p ω).1⟫
      ∂P.prod uniform) = 0 := by
  have ht : D.τ ∈ Icc (0:ℝ) 1 := ⟨D.level.1.le,D.level.2.le⟩
  have he := hc.law ht (conditional_null D P h hz)
  let f := fun x : W × Bool => centeredBool D.τ x.2 * ⟪u,z x.1⟫
  have hf : Measurable f :=
    ((show Measurable (centeredBool D.τ) from measurable_of_finite _).comp measurable_snd).mul
      (stronglyMeasurable_const.inner (𝕜 := ℝ)
        (a.meas.comp measurable_fst).stronglyMeasurable).measurable
  refine (he.comp hf).integral_eq.trans ?_
  simp only [Function.comp_apply, f, bool_score]
  exact null_weighted hz (a.direction u) (a.direction_int u)


theorem model [CompleteSpace V] (a : Projected D P z G J) (hc : Conditional P D.w (hit D hₙ) p)
    (hz : D.moment P h = 0)
    (hgap : (∫ ω, (if hit D hₙ ω.1 = star D.w (hit D hₙ) p D.τ ω then (0:ℝ) else 1)
      ∂P.prod uniform) ≤ ‖D.moment P hₙ‖) (n : ℕ) :
    PairKernel.Model (extension P n) (coupledSample D z hₙ p)
      (coefficient D P z hₙ) G ‖D.moment P hₙ‖ := by
  have hm := a.coupled_meas hc
  have hf (u : V) : Measurable (fun ω => ⟪u,z (D.w ω)⟫) :=
    (a.direction u).mono D.info_le le_rfl
  constructor
  · intro i
    exact hm.comp (measurable_pi_apply i)
  · exact iIndepFun_pi (μ := fun _ : Fin n => P.prod uniform)
      (X := fun _ => coupledObservation D z hₙ p) (fun _ => hm.aemeasurable)
  · exact fun _ _ => a.bounded _
  · exact fun _ _ => D.score_bound hₙ _
  · exact fun _ _ => bool_bound D.level _
  · intro i u
    exact (integral_observe (P := P) i ((hf u).pow_const 2)).trans (a.direction_sq_eq u)
  · intro i u
    exact (integral_observe (P := P) i ((D.score_meas hₙ).mul (hf u))).trans (a.projection hₙ u)
  · intro i u
    have hu := (stronglyMeasurable_const (b := u)).inner (𝕜 := ℝ) hm.fst.stronglyMeasurable
    exact (integral_eval (μ := P.prod uniform) i (hm.snd.snd.mul hu.measurable)).trans
      (a.aux_moment hc hz u)
  · intro i
    have hg : Measurable (fun ω => PairKernel.gap (coupledObservation D z hₙ p ω)) :=
      (hm.snd.fst.sub hm.snd.snd).pow_const _
    refine (integral_eval (μ := P.prod uniform) i hg).trans_le ?_
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall ?_))) hgap
    intro ω
    simp only [PairKernel.gap, coupledObservation]
    rw [← bool_score]
    cases hit D hₙ ω.1 <;> cases star D.w (hit D hₙ) p D.τ ω <;> norm_num [centeredBool]
    right
    ring

/-- Existence of a common coupling for every dimension and all projected
instrument functions. The success probability is chosen only once. -/
theorem coupled_models [CompleteSpace V] (D : Design H X W Z) (P : Measure Z)
    [IsProbabilityMeasure P] (h hₙ : H) (hz : D.moment P h = 0) :
    ∃ p : W → ℝ, (∀ n : ℕ, IdentDistrib
      (fun ω : Fin n → Z × ℝ => fun i => (D.w (ω i).1, star D.w (hit D hₙ) p D.τ (ω i)))
      (fun ω : Fin n → Z × ℝ => fun i => (D.w (ω i).1, hit D h (ω i).1))
      (extension P n) (extension P n)) ∧
      ∀ (z : W → V) (G J : ℝ), Projected D P z G J → ∀ n : ℕ,
        PairKernel.Model (extension P n) (coupledSample D z hₙ p)
          (coefficient D P z hₙ) G ‖D.moment P hₙ‖ := by
  obtain ⟨p, hc, hgap, hl⟩ := extend_design D P h hₙ hz
  exact ⟨p, hl, fun _ _ _ a => a.model hc hz hgap⟩

end Projected
end AHT.Size
