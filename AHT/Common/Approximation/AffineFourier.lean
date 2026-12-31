import AHT.Common.Approximation.Affine

/-! The L² change of variables follows from the integral formula on
Schwartz inputs by continuity. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Examples Spectrum FourierSpace FourierTransform SchwartzMap
noncomputable section
namespace AHT.Common.Approximation.Affine
variable {d : ℕ} (L : Euclidean d ≃L[ℝ] Euclidean d) (a : Euclidean d)
    (hs : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) (F : Coeff d)

theorem rescale_int (h : Integrable (⇑F) volume) : Integrable (⇑(rescale L a F)) volume := by
  have hi := (transport L.symm).integrable_comp_of_integrable
    (h.norm.smul_measure (jac_ne L.symm))
  exact (hi.const_mul (jac L).toReal).mono' (Lp.memLp _).aestronglyMeasurable
    ((rescale_norm L a F).mono fun _ hx => hx.le)

theorem phase_fourier (f : Euclidean d → ℂ) (z : Euclidean d) :
    𝓕 f z = ∫ x, phase x (-z) * f x := by
  rw [Real.fourier_eq']
  simp [phase,wave,neg_mul,mul_neg]

include hs in
theorem rescale_pointwise (z : Euclidean d) :
    𝓕 (⇑(rescale L a F)) z = 𝓕 (⇑F) (L z-a) := by
  let g (x : Euclidean d) := phase x (-z) * twist a F (L.symm x)
  rw [phase_fourier,phase_fourier]
  trans (jac L).toReal • ∫ x, g x
  · rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [rescale_ae L a F] with x hx
    rw [hx,mul_smul_comm]
  rw [← integral_smul_measure,← (transport L).integral_comp
    L.toHomeomorph.measurableEmbedding g]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [g,twist,L.symm_apply_apply,← mul_assoc,phase,← wave_add,
    inner_neg_right,inner_sub_right,hs]
  rw [show -inner ℝ x (L z) + inner ℝ x a = -(inner ℝ x (L z) - inner ℝ x a) by ring]

theorem agrees (h : Integrable (⇑F) volume) :
    𝓕 (⇑F) =ᵐ[volume] ⇑(𝓕 F : Coeff d) := by
  have he : (Lp.memLp F).toLp _ = F := Lp.ext (Lp.memLp F).coeFn_toLp
  simpa only [he] using fourier_agree h (Lp.memLp F)

include hs in
theorem rescale_identity :
    (𝓕 (rescale L a F) : Coeff d) = (composition L a).op (𝓕 F : Coeff d) := by
  let Q (H : Coeff d) :=
    (𝓕 (rescale L a H) : Coeff d) = (composition L a).op (𝓕 H : Coeff d)
  apply DenseRange.induction_on (p := Q)
    (SchwartzMap.denseRange_toLpCLM (E := Euclidean d) (F := ℂ)
      (μ := volume) (p := 2) ENNReal.ofNat_ne_top) F
  · exact isClosed_eq (continuous_fourier.comp (rescale L a).continuous)
      ((composition L a).op.continuous.comp continuous_fourier)
  intro g
  let G : Coeff d := g.toLp 2
  have hi : Integrable (⇑G) volume := g.integrable.congr (g.coeFn_toLp 2 volume).symm
  apply Lp.ext
  filter_upwards [agrees _ (rescale_int L a G hi),
    (composition L a).op_ae (𝓕 G : Coeff d),
    (composition L a).quasi.ae_eq (agrees G hi)] with z hz hz' he
  change (𝓕 (rescale L a G) : Coeff d) z = (composition L a).op (𝓕 G : Coeff d) z
  rw [← hz,hz',← he]
  exact rescale_pointwise L a hs G z

end AHT.Common.Approximation.Affine
