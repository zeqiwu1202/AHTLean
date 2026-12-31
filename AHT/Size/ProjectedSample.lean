import AHT.Size.DesignMoments

/-! # The projected null sample on the common extension in Lemmas B.11 and B.12 -/

open Filter Set MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size

open Coupling

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design H X W Z} {P : Measure Z} [IsProbabilityMeasure P] {h : H}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] {z : W → V} {G J : ℝ}

instance extensionProb (P : Measure Z) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (extension P n) := by unfold extension; infer_instance

theorem evaluation {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun ω : Fin n → Z × ℝ => (ω i).1) (extension P n) P :=
  measurePreserving_fst.comp (measurePreserving_eval (fun _ => P.prod uniform) i)

def nullSample (D : Design H X W Z) (z : W → V) (h : H) {n : ℕ}
    (i : Fin n) (ω : Fin n → Z × ℝ) := standardized D z h (ω i).1

namespace Projected

theorem law (p : Projected D P z G J) {n : ℕ} (i : Fin n) :
    IdentDistrib (nullSample D z h i) (standardized D z h) (extension P n) P := by
  have hm := (p.measurable h).comp (evaluation (P := P) i).measurable
  refine ⟨hm.aemeasurable, (p.measurable h).aemeasurable, ?_⟩
  change (extension P n).map (standardized D z h ∘
    (fun ω : Fin n → Z × ℝ => (ω i).1)) = _
  rw [← Measure.map_map (p.measurable h) (evaluation (P := P) i).measurable,
    (evaluation (P := P) i).map_eq]

theorem iid (p : Projected D P z G J) {n : ℕ} (i k : Fin n) :
    IdentDistrib (nullSample D z h i) (nullSample D z h k) (extension P n) (extension P n) :=
  (p.law i).trans (p.law k).symm

theorem graph_sample [CompleteSpace V] (p : Projected D P z G J) (hz : D.moment P h = 0)
    (n : ℕ) : Graph.Sample (extension P n) (nullSample D z h) (G / √(weight D.τ)) J := by
  constructor
  · intro i
    exact (p.measurable h).comp (evaluation (P := P) i).measurable
  · exact iIndepFun_pi (μ := fun _ : Fin n => P.prod uniform)
      (X := fun _ => standardized D z h ∘ Prod.fst)
      (fun _ => ((p.measurable h).comp measurable_fst).aemeasurable)
  · intro i
    exact ((p.law (h := h) i).integral_eq).trans (p.centered hz)
  · exact fun _ _ => p.bound h _
  · intro i
    have hm : Measurable (fun v : V => ‖v‖ ^ 2) := by fun_prop
    exact ((p.law (h := h) i).comp hm).integral_eq.trans (p.trace_standardized hz)
  · intro i u v
    have hm : Measurable (fun a : V => ⟪u,a⟫ * ⟪v,a⟫) := by
      have hx (c : V) := (stronglyMeasurable_const (b := c)).inner (𝕜 := ℝ)
        (measurable_id (α := V)).stronglyMeasurable
      exact ((hx u).mul (hx v)).measurable
    exact ((p.law (h := h) i).comp hm).integral_eq.trans (p.isotropic_standardized hz u v)

end Projected
end AHT.Size
