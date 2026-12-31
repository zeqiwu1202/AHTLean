import AHT.Power.Mean

/-!
# Deterministic transfer from the oracle to the feasible statistic

All matrices can depend on the realized data. The inequality uses only
the norm of ΛΛᵀ−AᵀA, the observed full empirical mean, and the instrument
envelope. Diagonal deletion is exact for each realization.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks Spectral ContinuousLinearMap
open scoped RealInnerProductSpace

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {D : Design I X W Z} {n j k : ℕ} {d G : ℝ}

def coefficient (U : Vec j →L[ℝ] Vec k) := U.comp (adjoint U)

def form (U : Vec j →L[ℝ] Vec k) (y : Fin n → Vec k) :=
  quadratic (fun i => adjoint U (y i))

def feasible (D : Design I X W Z) (b : W → Vec k) (U : Vec j →L[ℝ] Vec k)
    (z : Fin n → Z) (i : I) :=
  form U (fun l => instrumentScore D b i (z l)) / (n*normalizer D.τ j)

theorem feasible_synth (A : Vec j →ₗᵢ[ℝ] Vec k) (b : W → Vec k) (z : Fin n → Z) (i : I) :
    feasible D b (synth A) z i = oracle D (rowInstrument A b) z i := by
  simp only [feasible,form,oracle,rowInstrument,analysisMap,instrumentScore,map_smul]

theorem form_eq (U : Vec j →L[ℝ] Vec k) (y : Fin n → Vec k) :
    form U y = ⟪∑ i, y i,coefficient U (∑ i, y i)⟫ - ∑ i, ⟪y i,coefficient U (y i)⟫ := by
  rw [form,quadratic,off_identity,← map_sum]
  simp only [coefficient,comp_apply,adjoint_inner_left]

theorem form_delta {U V : Vec j →L[ℝ] Vec k} (hd : ‖coefficient U - coefficient V‖ ≤ d)
    (y : Fin n → Vec k) (hy : ∀ i, ‖y i‖ ≤ G) :
    |form U y - form V y| ≤ d * (‖∑ i, y i‖^2 + n*G^2) := by
  have hd' := (norm_nonneg _).trans hd
  have hh (v : Vec k) :
      |⟪v,coefficient U v⟫ - ⟪v,coefficient V v⟫| ≤ d*‖v‖^2 := by
    rw [← inner_sub_right,← ContinuousLinearMap.sub_apply]
    have hb := ((coefficient U - coefficient V).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring))
  rw [form_eq,form_eq,sub_sub_sub_comm,← Finset.sum_sub_distrib,mul_add]
  refine (abs_sub _ _).trans (add_le_add (hh _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i : Fin n) : |⟪y i,coefficient U (y i)⟫ - ⟪y i,coefficient V (y i)⟫| ≤
      d*G^2 := (hh _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy i) _) hd')
  refine (Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem norm_sum_mean (D : Design I X W Z) (b : W → Vec k) (z : Fin n → Z) (i : I)
    (hn : 0 < n) :
    ‖∑ l, instrumentScore D b i (z l)‖ = n*‖mean D b i z‖ := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [mean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn'),mul_inv_cancel_left₀ hn'.ne']

theorem transfer (A : Vec j →ₗᵢ[ℝ] Vec k) {U : Vec j →L[ℝ] Vec k}
    (hd : ‖coefficient U - projector A‖ ≤ d) {b : W → Vec k} (hg : ∀ w, ‖b w‖ ≤ G)
    (z : Fin n → Z) (i : I) (hn : 0 < n) :
    |feasible D b U z i - oracle D (rowInstrument A b) z i| ≤
      d * ((n * ‖mean D b i z‖)^2 + n*G^2) / (n*normalizer D.τ j) := by
  have hτ := mul_pos D.level.1 (sub_pos.mpr D.level.2)
  have hden : 0 ≤ n*normalizer D.τ j := by unfold normalizer; positivity
  rw [← feasible_synth,feasible,feasible,← sub_div,abs_div,abs_of_nonneg hden,
    ← norm_sum_mean D b z i hn]
  exact div_le_div_of_nonneg_right (form_delta (V := synth A) hd _
    (fun _ => instrumentScore_bound D hg i _)) hden

theorem oracle_identity (D : Design I X W Z) (Q : W → Vec j)
    (z : Fin n → Z) (i : I) (hn : 0 < n) :
    oracle D Q z i = ((n * ‖mean D Q i z‖)^2 -
      ∑ l, ‖instrumentScore D Q i (z l)‖^2) / (n*normalizer D.τ j) := by
  change quadratic (fun l => instrumentScore D Q i (z l)) / _ = _
  rw [quadratic,off_identity]
  simp only [real_inner_self_eq_norm_sq,norm_sum_mean D Q z i hn]

theorem oracle_diagonal (D : Design I X W Z) {Q : W → Vec j} (hg : ∀ w, ‖Q w‖ ≤ G)
    (z : Fin n → Z) (i : I) (hn : 0 < n) :
    ((n * ‖mean D Q i z‖)^2 - n*G^2) / (n*normalizer D.τ j) ≤ oracle D Q z i := by
  have hτ := mul_pos D.level.1 (sub_pos.mpr D.level.2)
  rw [oracle_identity D Q z i hn]
  refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) (by unfold normalizer; positivity)
  refine (Finset.sum_le_sum (fun l _ => pow_le_pow_left₀
    (norm_nonneg _) (instrumentScore_bound D hg i (z l)) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end AHT.Power
