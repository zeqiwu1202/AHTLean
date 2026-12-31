import AHT.Applications.Design.ChoiceShares
import AHT.Applications.Design.System

/-! The nested and normal formulas are both mixtures of logits after
conditioning on the group shock and using the outside good as the
reference. This allows one inverse result to cover both cases. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Logit

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → I → ℝ} {q x y : I → ℝ}

variable {G : Type} {g : I → G} {r : ℝ}

def normalized (g : I → G) (r : ℝ) (v : I → ℝ) (z : Option G → ℝ) (i : I) :=
  (v i + z (some (g i)) - z none) / (1-r)

theorem normalize (g : I → G) (r : ℝ) (v x : I → ℝ) (z : Option G → ℝ) (i : I) :
    share ((fun j => x j/(1-r)) + normalized g r v z) i =
    normal g (v+x) r (fun a => z (some a)) (z none) i := by
  let c := exp (z none/(1-r))
  let d j := exp (((v+x) j + z (some (g j)))/(1-r))
  have he (j : I) :
      exp (((fun k => x k/(1-r))+normalized g r v z) j) = d j / c := by
    unfold d c
    rw [← exp_sub]
    congr 1
    simp only [Pi.add_apply,normalized]
    ring
  rw [share,he,scale]
  simp_rw [he,← Finset.sum_div]
  have hc : 0 < c := exp_pos _
  change d i/c/(1+(∑ j, d j)/c) = d i/(c+∑ j, d j)
  rw [one_add_div hc.ne',div_div_div_cancel_right₀ hc.ne']

def random (g : I → G) (r : ℝ) (F : Ω → I → ℝ) (u : Ω × (Option G → ℝ)) :=
  normalized g r (F u.1) u.2

omit [Fintype I] in
theorem random_meas (g : I → G) (r : ℝ) (hF : Measurable F) :
    Measurable (random g r F) := by
  apply measurable_pi_lambda
  intro i
  unfold random normalized
  fun_prop

theorem normal_market (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : Measure (Option G → ℝ)) [IsProbabilityMeasure κ] (g : I → G) (r : ℝ)
    (hF : Measurable F) (x : I → ℝ) (i : I) :
    market (μ.prod κ) (random g r F) (fun j => x j/(1-r)) i =
    ∫ ω, ∫ z, normal g (F ω+x) r (fun a => z (some a)) (z none) i ∂κ ∂μ := by
  rw [market,integral_prod _ (integrable _ (random_meas g r hF) _ _)]
  simp_rw [random,normalize]

variable [Fintype G] [DecidableEq I] [DecidableEq G] {Ξ : Type} [MeasurableSpace Ξ]
  {P : Measure Ξ} [IsProbabilityMeasure P] {e : Option I → Ξ → ℝ}
  {ν : Option G → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]

theorem segment_integral (h : Gumbel.Draws P e) (hr : r < 1) (hg : Function.Surjective g)
    (hν : ∀ a, Gumbel.Component (ν a) (1-r)) (v : I → ℝ) (i : I) :
    (∫ z, normal g v r (fun a => z (some a)) (z none) i ∂Measure.pi ν) = nested g v r i := by
  let U := Gumbel.scores (Option.map g) (1-r) (OwnPrice.outside v) e
  have hm (j : Option I) : Measurable (U j) := by
    have := h.meas j
    unfold U Gumbel.scores
    fun_prop
  have hs : MeasurableSet (Gumbel.choose U (some i)) := by
    simp only [Gumbel.choose,setOf_forall]
    exact MeasurableSet.iInter (fun j => measurableSet_le (hm j) (hm _))
  rw [← Gumbel.segmented h hr hg hν,Gumbel.fibers hs]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Gumbel.normal h hr]
  congr 1
  ext ω
  simp only [Gumbel.choose,mem_preimage,mem_setOf_eq,U,Gumbel.scores]
  apply forall_congr'
  rintro (_|j) <;> simp [Gumbel.signal,OwnPrice.outside]

theorem nested_market (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    (h : Gumbel.Draws P e) (hr : r < 1) (hg : Function.Surjective g)
    (hν : ∀ a, Gumbel.Component (ν a) (1-r)) (x : I → ℝ) (i : I) :
    market (μ.prod (Measure.pi ν)) (random g r F) (fun j => x j/(1-r)) i =
    ∫ ω, nested g (F ω+x) r i ∂μ := by
  rw [normal_market _ _ _ _ hF]
  simp_rw [segment_integral h hr hg hν]

end AHT.Applications.Design.Logit
