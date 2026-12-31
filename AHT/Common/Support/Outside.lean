import AHT.Common.Generated

/-! Off the structural cells the conditional structural law is uniform.
This gives exact cancellation against every instrument direction. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support

variable {d m J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ s w : ℝ} {H : Baseline Q B τ} {D : Domains U ν}
    {p : ProbabilityMeasure (Model.Obs d X)}
    {f : X → ℝ} {g : Point d → ℝ}

theorem model_zero (P : Model d J μ) (φ : P.Functions) (hf : Measurable f)
    (hz : ∫ x, f x ∂μ = 0)
    (ha : ∀ᵐ x ∂μ, (∃ j, x ∈ P.A.E j) → f x = 0)
    (hi : Integrable (fun z : Model.Obs d X => f z.2.1 * g z.1) (P.obsLaw φ)) :
    ∫ z, f z.2.1 * g z.1 ∂P.obsLaw φ = 0 := by
  haveI := P.conditional_markov φ.property
  unfold Model.obsLaw Model.joint at hi ⊢
  rw [Measure.integral_compProd hi]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  rw [integral_mul_const]
  suffices hh : ∫ z, f z.1 ∂P.conditional φ.val y = 0 by rw [hh,zero_mul]; rfl
  have h : MeasurePreserving Prod.fst (P.conditional φ.val y) (P.xLaw y) :=
    ⟨measurable_fst,P.conditional_X φ.property y⟩
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq,
    Model.xLaw,P.G.xLaw_integral P.balanced P.ν₀.le P.ν₁,← hz]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  by_cases he : ∃ j, x ∈ P.A.E j
  · rw [hx he,zero_mul]
  rw [Grid.design,Design.p_outside (A := P.A.toRegions) (not_exists.mp he),mul_one]

theorem generated_zero (hp : Generated D H s w p) (hf : Measurable f) (hg : Measurable g)
    (hz : ∫ x, f x ∂μ = 0)
    (ha : ∀ᵐ x ∂μ, x ∈ Q.region → f x = 0)
    (hi : Integrable (fun z : Model.Obs d X => f z.2.1 * g z.1) (p : Measure (Model.Obs d X))) :
    ∫ z, f z.2.1 * g z.1 ∂(p : Measure (Model.Obs d X)) = 0 := by
  cases hp with
  | model b x hs hη hΔ φ =>
    let P := H.model (D.tiling b x) (D.grid b x) (Smoothness.rangeScales D b x hs w hη hΔ)
    apply model_zero P φ hf hz _ hi
    filter_upwards [ha] with y hy
    rintro ⟨j,hj⟩
    exact hy hj.1
  | threshold b x r P θ hθ =>
    have he := P.product_design hθ
    have hm : Measurable (fun z : Point d × X => g z.1 * f z.2) :=
      (hg.comp measurable_fst).mul (hf.comp measurable_snd)
    simp_rw [mul_comm (f _)]
    exact (integral_map he.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by erw [he.map_eq,integral_prod_mul,hz,mul_zero])

end AHT.Common.Support
