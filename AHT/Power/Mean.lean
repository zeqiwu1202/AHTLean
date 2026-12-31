import AHT.Power.Family

/-!
# Relating the unrestricted empirical mean to the projected signal
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks Spectral
open scoped RealInnerProductSpace

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
  {H : Classes I} {n j k : ℕ} {C Λ C₁ c b₀ w B : ℝ}

def instrumentScore (D : Design I X W Z) (b : W → Vec k) (i : I) (z : Z) :=
  D.score i z • b (D.w z)

def mean (D : Design I X W Z) (b : W → Vec k) (i : I) (z : Fin n → Z) :=
  (n:ℝ)⁻¹ • ∑ l, instrumentScore D b i (z l)

def population (D : Design I X W Z) (μ : Measure Z) (b : W → Vec k) (i : I) :=
  ∫ z, instrumentScore D b i z ∂μ

theorem instrumentScore_bound (D : Design I X W Z) {b : W → Vec k} {G : ℝ}
    (hg : ∀ w, ‖b w‖ ≤ G) (i : I) (z : Z) : ‖instrumentScore D b i z‖ ≤ G := by
  rw [instrumentScore,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (D.score_bound _ _)).trans (hg _)

theorem instrumentScore_int (D : Design I X W Z) (μ : Measure Z) [IsProbabilityMeasure μ]
    {b : W → Vec k} {G : ℝ} (hm : StronglyMeasurable b)
    (hg : ∀ w, ‖b w‖ ≤ G) (i : I) : Integrable (instrumentScore D b i) μ :=
  (integrable_const _).mono'
    (((D.score_meas i).stronglyMeasurable.smul
      (hm.comp_measurable D.w_meas)).aestronglyMeasurable)
    (.of_forall (instrumentScore_bound D hg i))

theorem population_eq (F : D.ConditionalDensity μ B) {b : W → Vec k} {G : ℝ}
    (hw : Instruments (μ.map D.state) (selected X b))
    (hm : StronglyMeasurable b) (hg : ∀ w, ‖b w‖ ≤ G) (i : I) :
    population D μ b i = projected F b (D.eval i) := by
  apply ext_inner_left ℝ
  intro v
  unfold population
  rw [← integral_inner (instrumentScore_int D μ hm hg i),projected_inner F hw]
  simp only [instrumentScore,real_inner_smul_right,mul_comm]

theorem mean_deviation (D : Design I X W Z) (μ : Measure Z) (b : W → Vec k)
    (hn : 0 < n) (i : I) (z : Fin n → Z) :
    mean D b i z - population D μ b i =
      Empirical.vectorDev D μ (fun t => b (D.w t)) z i := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  simp only [Empirical.vectorDev,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ hp]
  rfl

theorem population_le (T : Dictionary D μ k C) (i : I) :
    ‖population D μ T.b i‖ ≤ ‖D.moment μ i‖ := by
  have hi := instrumentScore_int D μ T.meas T.bound i
  let m := population D μ T.b i
  have he : ⟪T.isometry m,D.moment μ i⟫ = ⟪m,m⟫ := by
    rw [T.dual]
    change _ = ⟪m,∫ z, instrumentScore D T.b i z ∂μ⟫
    rw [← integral_inner hi]
    simp only [instrumentScore,real_inner_smul_right,mul_comm]
  have hb := real_inner_le_norm (T.isometry m) (D.moment μ i)
  rw [he,real_inner_self_eq_norm_sq,T.isometry.norm_map,pow_two] at hb
  rcases (norm_nonneg m).eq_or_lt with h | h
  · exact h.ge.trans (norm_nonneg _)
  · exact le_of_mul_le_mul_left hb h

theorem mean_projection (A : Vec j →ₗᵢ[ℝ] Vec k) (b : W → Vec k)
    (i : I) (z : Fin n → Z) :
    mean D (rowInstrument A b) i z = analysisMap A (mean D b i z) := by
  simp only [mean,instrumentScore,rowInstrument,map_smul,map_sum]

theorem population_projection (A : Vec j →ₗᵢ[ℝ] Vec k) (T : Dictionary D μ k C)
    (i : I) : population D μ (rowInstrument A T.b) i = analysisMap A (population D μ T.b i) := by
  unfold population
  rw [← (analysisMap A).integral_comp_comm (instrumentScore_int D μ T.meas T.bound i)]
  simp only [instrumentScore,rowInstrument,map_smul]

theorem deviation_projection (A : Vec j →ₗᵢ[ℝ] Vec k) (T : Dictionary D μ k C)
    (i : I) (z : Fin n → Z) :
    ‖mean D (rowInstrument A T.b) i z - population D μ (rowInstrument A T.b) i‖ ≤
      ‖mean D T.b i z - population D μ T.b i‖ := by
  rw [mean_projection,population_projection A T,← map_sub]
  have hh := split_norm A (mean D T.b i z - population D μ T.b i)
  have he := sq_nonneg ‖Spectral.residual A (mean D T.b i z - population D μ T.b i)‖
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

namespace Geometry

variable (Y : Geometry D μ H j Λ C C₁ c b₀ w)

theorem pop_eq (F : D.ConditionalDensity μ B) (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (i : I) :
    population D μ Y.instrument i = projected F Y.instrument (D.eval i) :=
  population_eq F (selected_instruments D Y.instrument_meas (Y.bound hC hΛ) Y.white)
    Y.instrument_meas (Y.bound hC hΛ) i

theorem moment_bound (F : D.ConditionalDensity μ B)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (h₁ : 0 ≤ C₁) (hc : 0 < c) (hb : 0 < b₀)
    {δ : ℝ} (hd : 0 < δ) (hw : 0 < w) (hj : δ ^ (-(1/w)) ≤ j)
    {i : I} (hi : i ∈ H.restricted) :
    c * ‖population D μ Y.T.b i‖ ≤
      ‖projected F Y.instrument (D.eval i)‖ + C₁*b₀^(-w)*δ := by
  have hj' := (rpow_pos_of_pos hd _).trans_le hj
  have hin := selected_instruments D Y.instrument_meas (Y.bound hC hΛ) Y.white
  let V := LinearMap.range Y.coordinates.U.toLinearMap
  haveI := Y.coordinates.hasProjection
  have he := (Bridge.sieve_bridge H (D.moment μ) Y.coordinates.inclusion hb hj'
    hw Y.coordinates.retained hc.le h₁ Y.coordinates.approximation H.inhabited
    (Set.Subset.refl _)).1 i hi
  have hnorm : ‖V.starProjection (D.moment μ i)‖ = ‖projected F Y.instrument (D.eval i)‖ := by
    refine coordinate_norm Y.coordinates.U ?_
    intro v
    rw [projected_inner F hin]
    simp_rw [instrument,rowInstrument,analysisMap,ContinuousLinearMap.adjoint_inner_right]
    exact (Y.T.dual (Y.A v) i).symm
  change _ ≤ ‖V.starProjection (D.moment μ i)‖ at he
  rw [hnorm] at he
  have hh := mul_le_mul_of_nonneg_left (Bridge.inverse_dimension hd hw hj)
    (show 0 ≤ C₁*b₀^(-w) by positivity)
  linarith only [he,hh,mul_le_mul_of_nonneg_left (population_le Y.T i) hc.le]

end Geometry
end
end AHT.Power
