import AHT.Applications.Design.Composite

/-! Direct statement for the population experiment. A generated
observation reports the conditional market shares in log-ratio
coordinates. No assumption on the inverse map is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Logit

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → I → ℝ} {q x y : I → ℝ}


variable [DecidableEq I] {X G : Type}
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (κ : Measure (Option G → ℝ)) [IsProbabilityMeasure κ]
  (g : I → G) (r : ℝ) (hr : r < 1)
  (V : X → Ω → I → ℝ) (hV : ∀ x, Measurable (V x))
  (v : X → I → ℝ) (i j : I)

def design : Market.Inverse X :=
  system (μ.prod κ) (fun u => random g r (V u)) (fun u => random_meas _ _ (hV u))
    v i j (sub_pos.mpr hr)

variable (x : ℝ × ℝ → X) (y : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → I → ℝ)

def reports (M : X → (I → ℝ) → I → ℝ) : Prop :=
  ∀ᵐ z ∂Market.quality.prod Market.quality,
    move (v (x z)) i (y z) = odds (M (x z) (ξ z)) ∧
    ξ z i = z.1 ∧ ξ z j = z.2

def reported (u : X) (a : I → ℝ) (k : I) :=
  ∫ ω, ∫ z, normal g (V u ω + a) r (fun b => z (some b)) (z none) k ∂κ ∂μ

theorem normal_recovery (he : reports v i j x y ξ (reported μ κ g r V)) :
    Market.Recovery (design μ κ g r hr V hV v i j) x y := by
  apply generate _ _ _ _ _ _ _ _ _ ξ
  filter_upwards [he] with z hz
  refine ⟨?_,hz.2⟩
  have hh : reported μ κ g r V (x z) (ξ z) =
      market (μ.prod κ) (random g r (V (x z))) (fun k => ξ z k/(1-r)) :=
    funext (fun k => (normal_market μ κ g r (hV (x z)) _ k).symm)
  obtain ⟨hp,hs⟩ := properties (μ.prod κ) (random_meas g r (hV (x z)))
    (fun k => ξ z k/(1-r))
  rw [hz.1,hh,recover hp hs]

theorem identified (he : reports v i j x y ξ (reported μ κ g r V)) :
    let D := design μ κ g r hr V hV v i j
    Function.Injective (fun t : Ico (0:ℝ) 1 => D.target t.property) ∧
    ∀ t, ∀ ht : t ∈ Ico (0:ℝ) 1,
      (∫ z, hit (y z) (D.target ht (x z)) ∂Market.quality.prod Market.quality) = 1/2 := by
  have hh := normal_recovery μ κ g r hr V hV v i j x y ξ he
  exact ⟨Market.continuum _ _ _ hh,fun _ ht => Market.median _ _ _ hh ht⟩

variable [Fintype G] [DecidableEq G] {Ξ : Type} [MeasurableSpace Ξ]
  {P : Measure Ξ} [IsProbabilityMeasure P] {e : Option I → Ξ → ℝ}
  {ν : Option G → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]

omit [IsProbabilityMeasure μ] in
include hr in
theorem nested_reports (h : Gumbel.Draws P e) (hg : Function.Surjective g)
    (hν : ∀ a, Gumbel.Component (ν a) (1-r))
    (he : reports v i j x y ξ (fun u a k => ∫ ω, nested g (V u ω + a) r k ∂μ)) :
    reports v i j x y ξ (reported μ (Measure.pi ν) g r V) := by
  have hh : reported μ (Measure.pi ν) g r V =
      (fun u a k => ∫ ω, nested g (V u ω + a) r k ∂μ) := by
    ext u a k
    unfold reported
    simp_rw [segment_integral h hr hg hν]
  exact hh.symm ▸ he

end AHT.Applications.Design.Logit
