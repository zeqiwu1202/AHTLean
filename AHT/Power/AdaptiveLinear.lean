import AHT.Power.SelectedLinear
import AHT.Core.Uniform

/-!
# Lemma B.15 at the adaptive rate

Use the synthesized orthonormal coordinates to identify the norm of
the population moment with the norm of an orthogonal projection. The
assumed approximation inequality acts only on the retained subspace.
-/

namespace AHT.Power

noncomputable section
open Real MeasureTheory Blocks Spectral Submodule Filter
open scoped RealInnerProductSpace

universe u
variable {I X W E : Type*} {Z : Type u}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {j k : ℕ} {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
  {B Λ C s w c b₀ C₀ C₁ : ℝ}

theorem projected_inner (F : D.ConditionalDensity μ B)
    {Q : W → Vec j} (hw : Instruments (μ.map D.state) (selected X Q)) (i : I) (v : Vec j) :
    ⟪v,projected F Q (D.eval i)⟫ = ∫ z, ⟪v,Q (D.w z)⟫ * D.score i z ∂μ := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  have hi := hw.integrable_score F.outcomeKernel measurable_fst (D.eval_meas i)
    ⟨D.level.1.le,D.level.2.le⟩
  unfold projected moment
  rw [← integral_inner hi,← F.joint_law,integral_map D.observation_meas.aemeasurable]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [real_inner_smul_right,mul_comm,D.power_score]
    rfl
  · rw [F.joint_law]
    exact (hi.const_inner v).aestronglyMeasurable

theorem selected_separation
    (F : D.ConditionalDensity μ B) (C : Classes I) (m : I → E)
    {Q : W → Vec j} (hw : Instruments (μ.map D.state) (selected X Q))
    (U : Vec j →ₗᵢ[ℝ] E) {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    (hcoord : ∀ i ∈ C.restricted, ∀ v, ⟪U v,m i⟫ =
      ∫ z, ⟪v,Q (D.w z)⟫ * D.score i z ∂μ)
    (hV : V ≤ LinearMap.range U.toLinearMap)
    {M δ r : ℝ} (hd : 0 < δ) (hw' : 0 < w) (hc : 0 < c)
    (hb : 0 < b₀) (hC : 0 ≤ C₁)
    (hj : δ ^ (-(1/w)) ≤ j) (hr : b₀ * j ≤ r)
    (happ : ∀ i ∈ C.restricted, c * ‖m i‖ - C₁ * r ^ (-w) ≤ ‖V.starProjection (m i)‖)
    (halt : M * δ / c ≤ C.separation m) {i : I} (hi : i ∈ C.restricted) :
    (M - C₁*b₀^(-w))*δ ≤ ‖projected F Q (D.eval i)‖ := by
  have hj' := (rpow_pos_of_pos hd _).trans_le hj
  have hbridge := (Bridge.sieve_bridge C m hV hb hj' hw' hr hc.le hC happ
    C.inhabited (Set.Subset.refl _)).1
  rw [← coordinate_norm U (g := m i) (fun v =>
    (projected_inner F hw i v).trans (hcoord i hi v).symm)]
  exact Bridge.selected_signal C m hd hw' hc (by positivity) hj hbridge halt hi

/-- Primitive geometry used for each selected pair. The equality involving
U is the defining moment identity for testing m against the instruments. -/
structure Coordinates (D : Design I X W Z) (μ : Measure Z)
    (H : Classes I) (m : I → E) (j : ℕ) (Λ C₀ C₁ c b₀ w : ℝ) where
  k : ℕ
  b : W → Vec k
  A : Vec j →ₗᵢ[ℝ] Vec k
  U : Vec j →ₗᵢ[ℝ] E
  V : Submodule ℝ E
  hasProjection : V.HasOrthogonalProjection
  r : ℝ
  k_bound : k ≤ Λ*j
  b_meas : StronglyMeasurable b
  b_bound : ∀ y, ‖b y‖ ≤ C₀ * √k
  b_white : ∀ v, (∫ z, ⟪v,b (D.w z)⟫^2 ∂μ) = ‖v‖^2
  dual : ∀ i ∈ H.restricted, ∀ v, ⟪U v,m i⟫ =
      ∫ z, ⟪A v,b (D.w z)⟫ * D.score i z ∂μ
  inclusion : V ≤ LinearMap.range U.toLinearMap
  retained : b₀ * j ≤ r
  approximation : ∀ i ∈ H.restricted, c * ‖m i‖ - C₁ * r ^ (-w) ≤ ‖V.starProjection (m i)‖

variable [Nonempty X]

/-- The linear fluctuation event is uniform over alternatives in the
problem of moments, at the actual three-term adaptive rate. -/
theorem adaptive_linear {P : Type*} (D : Design I X W Z)
    (H : Classes I) (E : P → Type*) [∀ p, NormedAddCommGroup (E p)]
    [∀ p, InnerProductSpace ℝ (E p)]
    (law : P → ProbabilityMeasure Z) (m : ∀ p, I → E p)
    (F : ∀ p, D.ConditionalDensity (law p : Measure Z) B)
    (hw : 3/4 < w) (hs : w < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (hc : 0 < c) (hb : 0 < b₀)
    (he : entropy (D.eval '' H.restricted) C (1/s))
    (S : ℕ → P → Set I) (hS : ∀ᶠ n in atTop, ∀ p, S n p ⊆ H.restricted ∧
      PointwiseMeasurable (D.score '' (S n p)))
    (J : ℕ → P → ℕ)
    (hJ : ∀ᶠ n : ℕ in atTop, ∀ p, rate n s w ^ (-(1/w)) ≤ J n p ∧
      (J n p : ℝ) ≤ 2 * rate n s w ^ (-(1/w)))
    (Y : ∀ n p, Coordinates D (law p : Measure Z) H (m p) (J n p) Λ C₀ C₁ c b₀ w)
    (bo : Empirical.Bousquet Z ℕ)
    (han₁ : Empirical.HanOne.{u,0} (1/s) (max 1 (C * (B+1)^(1/s))))
    (vdw : Empirical.VanDerVaartWellner.{u,0}) :
    ∀ᶠ M in atTop, (Problem.ofMoments H E law m).high
      (fun n => (Problem.ofMoments H E law m).alternative (M * rate n s w / c))
      (fun n p => (linearFailure (F p) (S n p) (rowInstrument (Y n p).A (Y n p).b) n)ᶜ) := by
  have hw' : 0 < w := by linarith
  have hs' := hw'.trans hs
  let L := max 1 Λ
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [linear_uniform D (max C₀ (C₀*√Λ)) 2 L (C₁*b₀^(-w)) hL (by positivity : 0 < 1/s)
    (one_div_lt_one_div_of_lt hw' hs) ((div_lt_iff₀ hw').mpr (by linarith))
    hB hC he bo han₁ vdw] with M hM
  intro ε hε
  filter_upwards [hM ε hε,hS,hJ,eventually_ge_atTop (1:ℕ),
    Linear.paper_window s w L hw hs] with n hn hsieve hgrid hn' hwnd
  intro p hp
  have hn₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hd : 0 < rate n s w :=
    (rpow_pos_of_pos (zero_lt_one.trans_le hn₀) _).trans_le
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd' := rate_le_one hn₀ hw' hs
  have hj : 1 ≤ (J n p : ℝ) := (one_le_rpow_of_pos_of_le_one_of_nonpos hd hd'
    (neg_nonpos.mpr (by positivity : 0 ≤ 1/w))).trans (hgrid p).1
  have hscl := selected_scale hn₀ hw hs hj (hgrid p).2
  let y := Y n p
  haveI := y.hasProjection
  have hm := row_meas y.A y.b_meas
  have hg := row_bound y.A h₀ hΛ y.k_bound y.b_bound
  have hv := row_isometry D y.A y.b_white
  have hinst := selected_instruments D hm hg hv
  rw [compl_compl]
  have hjk : J n p ≤ y.k := by
    simpa only [Vec,finrank_euclideanSpace,Fintype.card_fin] using
      (LinearMap.finrank_le_finrank_of_injective (f := y.A.toLinearMap) y.A.injective)
  have hk : 1 ≤ y.k := le_trans (by exact_mod_cast hj : 1 ≤ J n p) hjk
  have hbk : (y.k:ℝ) ≤ L * J n p := y.k_bound.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine hn _ (F p) _ (hsieve p).1 (hsieve p).2 _ _ hscl
    (hwnd _ (hgrid p).1 (hgrid p).2) (hgrid p).2 _ hk hbk y.A y.b y.b_meas
    (fun r => (y.b_bound r).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    y.b_white _ hm (fun r => (hg r).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity))) hv ?_ ?_
  · intro v r
    simp only [rowInstrument,analysisMap,ContinuousLinearMap.adjoint_inner_right]
    rfl
  intro i hi
  refine selected_separation (F p) H (m p) hinst y.U ?_ y.inclusion hd hw' hc hb h₁
    (hgrid p).1 y.retained y.approximation hp ((hsieve p).1 hi)
  intro i' hi' v
  simp_rw [rowInstrument,analysisMap,ContinuousLinearMap.adjoint_inner_right]
  exact y.dual i' hi' v

end
end AHT.Power
