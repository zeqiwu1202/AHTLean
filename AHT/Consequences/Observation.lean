import AHT.Consequences.Compression

/-! # Marginal isometries for a whitened dictionary and the population link -/

namespace AHT.Consequences
noncomputable section

open MeasureTheory Filter ContinuousLinearMap Spectral Covariance Asymptotics
open scoped RealInnerProductSpace

variable {X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {μ : Measure Z} [IsProbabilityMeasure μ] {x : Z → X} {w : Z → W}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ℝ} {ψ : X → E}

theorem marginal_frame (hx : Measurable x) (hm : StronglyMeasurable ψ)
    (hψ : White μ (ψ ∘ x) v) :
    ∃ U : E →ₗᵢ[ℝ] Lp ℝ 2 (μ.map x), ∀ a, ⇑(U a) =ᵐ[μ.map x] fun t => ⟪ψ t,a⟫ := by
  have hs (a : E) : StronglyMeasurable (fun t => ⟪ψ t,a⟫) :=
    hm.inner stronglyMeasurable_const
  have hi (a : E) : MemLp (fun t => ⟪ψ t,a⟫) 2 (μ.map x) := by
    rw [memLp_map_measure_iff (hs a).aestronglyMeasurable hx.aemeasurable]
    refine MemLp.of_bound ((hs a).comp_measurable hx).aestronglyMeasurable
      ((v+1)*‖a‖) (.of_forall fun z => ?_)
    exact (norm_inner_le_norm ((ψ ∘ x) z) a).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [hψ.bound z,sq_nonneg (‖(ψ ∘ x) z‖ - 1)]) (norm_nonneg a))
  let U : E →ₗ[ℝ] Lp ℝ 2 (μ.map x) := {
    toFun := fun a => (hi a).toLp _
    map_add' := by
      intro a b
      apply Lp.ext
      refine (hi (a+b)).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      filter_upwards [(hi a).coeFn_toLp,(hi b).coeFn_toLp] with t ht hy
      rw [Pi.add_apply,ht,hy,inner_add_right]
    map_smul' := by
      intro c a
      apply Lp.ext
      refine (hi (c • a)).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
      filter_upwards [(hi a).coeFn_toLp] with t ht
      rw [Pi.smul_apply,ht,real_inner_smul_right]
      rfl }
  have hU (a : E) : ⇑(U a) =ᵐ[μ.map x] fun t => ⟪ψ t,a⟫ := (hi a).coeFn_toLp
  have hu (a : E) : ‖U a‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← hψ.isotropic a]
    refine Eq.trans ?_ (integral_map hx.aemeasurable
      ((hs a).measurable.pow_const (2:ℕ)).aestronglyMeasurable)
    apply integral_congr_ae
    filter_upwards [hU a] with t ht
    simp only [Real.inner_apply,ht,sq]
  exact ⟨⟨U,hu⟩,hU⟩

abbrev Row (j : ℕ) := EuclideanSpace ℝ (Fin j)

theorem polynomial_cross {P : Type*} {k : ℕ → ℕ} {ν : ℕ → ℝ} {a d c₀ C₀ c C : ℝ}
    {m : P → Measure Z} [∀ p, IsProbabilityMeasure (m p)]
    (hx : Measurable x) (hw : Measurable w)
    (ψ : ∀ J, P → X → Row J) (b : ∀ J, P → W → Row (k J)) (L : ℕ → ℝ)
    (hψ : ∀ J p, White (m p) (ψ J p ∘ x) (L J))
    (hb : ∀ J p, White (m p) (b J p ∘ w) (L J))
    (U : ∀ J p, Row J →ₗᵢ[ℝ] Lp ℝ 2 ((m p).map x))
    (B : ∀ J p, Row (k J) →ₗᵢ[ℝ] Lp ℝ 2 ((m p).map w))
    (hU : ∀ J p z, ⇑(U J p z) =ᵐ[(m p).map x] fun t => ⟪ψ J p t,z⟫)
    (hB : ∀ J p z, ⇑(B J p z) =ᵐ[(m p).map w] fun t => ⟪b J p t,z⟫)
    (hc : 0 < c) (hC : 0 ≤ C)
    (e : ∀ p, HilbertBasis ℕ ℝ (Lp ℝ 2 ((m p).map x)))
    (hl : ∀ p, ExactLink (e p) ν (conditional ⟨hx,rfl⟩
      (show MeasurePreserving w (m p) ((m p).map w) from ⟨hw,rfl⟩)) c C)
    (hn : AntitoneOn ν (Set.Ici 1)) (hp : ∀ J > 0, 0 < ν J)
    (hν : ∀ᶠ J : ℕ in atTop, c₀*(J:ℝ)^(-a/d) ≤ ν J ∧ ν J ≤ C₀*(J:ℝ)^(-a/d))
    (hspan : ∀ J p, Set.range (U J p) = (initial (e p) J : Set (Lp ℝ 2 ((m p).map x))))
    {ε : ℕ → ℝ} (hε : ε =o[atTop] ν)
    (hsmall : ∀ᶠ J : ℕ in atTop, ∀ p, ∀ z ∈ initial (e p) J, ‖z‖ = 1 →
      bestError (B J p) (conditional ⟨hx,rfl⟩
        (show MeasurePreserving w (m p) ((m p).map w) from ⟨hw,rfl⟩) z) ≤ ε J) :
    ∀ᶠ J : ℕ in atTop, ∀ p, (c/2*c₀)*(J:ℝ)^(-a/d) ≤
      minStretch (cross (m p) (ψ J p ∘ x) (b J p ∘ w)) ∧
      minStretch (cross (m p) (ψ J p ∘ x) (b J p ∘ w)) ≤ (C*C₀)*(J:ℝ)^(-a/d) := by
  let T := fun p => conditional
    (show MeasurePreserving x (m p) ((m p).map x) from ⟨hx,rfl⟩)
    (show MeasurePreserving w (m p) ((m p).map w) from ⟨hw,rfl⟩)
  filter_upwards [polynomial_sieve hc hC e T U B hl hn hp hν hspan hε hsmall] with J hJ p
  rw [cross_compression ⟨hx,rfl⟩ ⟨hw,rfl⟩ (hψ J p) (hb J p)
    (U J p) (B J p) (hU J p) (hB J p)]
  exact hJ p

end
end AHT.Consequences
