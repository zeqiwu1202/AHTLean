import AHT.LowerBound.Realization

/-! Uniform moment bound for the threshold law. The intercept and slope
are bounded by one via centering and L² orthogonality. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.Threshold.Setting
open Bump

variable {d J L : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {P : Model d J μ} {Q : Pair L} {cD : ℝ}
    (F : Setting P Q cD) {θ : Fin J → ℝ} (hθ : Box θ) (φ : P.Functions)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ[ℝ] Point d → ℝ} {S C : ℝ}

include hθ

theorem moment_bound (w : Point d) : ‖F.moment θ φ w‖ ≤ 1 := by
  rw [← F.conditional θ φ]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (F.originalPdf hθ).mean_bound (P.core.score_meas φ) (P.core.score_bound φ) (w,x,0)

theorem intercept_bound : |F.intercept φ| ≤ 1 := by
  have he : ∫ w, F.moment θ φ w ∂P.G.law = F.intercept φ := by
    unfold moment
    rw [integral_add (integrable_const _)
      (((P.G.u_mem none).integrable (by norm_num)).const_mul _),integral_const_mul,
      P.G.u_mean]
    simp
  rw [← he,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (F.moment_bound hθ φ))).trans (by simp)

theorem slope_abs : |F.slope θ φ| ≤ 1 := by
  have hs := abs_real_inner_le_norm ((F.moment_mem θ φ).toLp _) (P.G.profiles.u none)
  rw [F.slope_integral φ θ, P.G.profiles.orthonormal.norm_eq_one, mul_one,
    Lp.norm_def,eLpNorm_congr_ae (F.moment_mem θ φ).coeFn_toLp] at hs
  refine hs.trans ?_
  have he : eLpNorm (F.moment θ φ) 2 P.G.law ≤ 1 := by
    refine (eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall
      (F.moment_bound hθ φ))).trans ?_
    simp
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top he

theorem moment_realized (H : FixedProfiles P.G A S) :
    Represented A P.G.law (F.moment θ φ) (2*S) := by
  have ha := (H.one.scale (F.intercept φ)).mono
    (mul_le_of_le_one_left H.pos (F.intercept_bound hθ φ))
  have hb := (H.auxiliary.scale (F.slope θ φ)).mono
    (mul_le_of_le_one_left H.pos (F.slope_abs hθ φ))
  rw [two_mul]
  exact (ha.add hb).congr (fun w => by simp [moment])

theorem regular_law (K : Classes P.Functions) {ξ : Measure X} {ν : Measure (Point d)}
    (H : FixedProfiles P.G A S) (hx : μ ≪ ξ) (hw : volume.restrict P.G.domain ≪ ν)
    (hc : max 1 (3*P.c/2) ≤ C) (hs : 2*S ≤ C) :
    originalRegular K ⟨P.τ₀,P.τ₁⟩ ξ ν A C ⟨F.law θ,inferInstance⟩ :=
  F.original_regular hθ hx hw hc (fun h _ => (F.moment_realized hθ h H).mono hs)

end AHT.LowerBound.Threshold.Setting
