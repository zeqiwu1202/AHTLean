import AHT.LowerBound.Likelihood

/-! L² norm of a coordinate perturbation in the boundary experiment. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Bump Design
variable {d J : ℕ}

namespace Grid
variable (G : Grid d J)

def bSq := G.side none ^ d / J * sqMass d / volume.real G.domain

theorem b_inner (j k : Fin J) :
    inner ℝ (G.profiles.b j) (G.profiles.b k) = if j = k then G.bSq else 0 := by
  change inner ℝ ((G.b_mem j).toLp _) ((G.b_mem k).toLp _) = _
  rw [G.inner_eq]
  by_cases h : j = k
  · subst k
    rw [if_pos rfl, G.average]
    simp only [b, ← pow_two, local_sq (G.side_pos _) (G.contained _), G.local_size, bSq]
  have hz (x : Point d) : G.b j x * G.b k x = 0 := by
    exact mul_eq_zero.mpr (local_disjoint (G.side_pos _) (G.side_pos _)
      (G.disjoint (some j) (some k) (by simpa using h)) x)
  simp only [if_neg h, hz, integral_zero]

theorem bSq_bound : G.bSq ≤ 1/J := by
  have hp : 0 < (J:ℝ) := by exact_mod_cast G.count
  have hm : (G.side none)^d ≤ volume.real G.domain := by
    have hv := (ENNReal.toReal_pos_iff.mp G.pos).2
    rw [← cell_volume (G.a none) (G.side_pos none)]
    exact ENNReal.toReal_mono hv.ne (measure_mono (G.contained none))
  unfold bSq
  calc
    _ ≤ (G.side none ^ d / J) / volume.real G.domain := by
      have h := G.side_pos none
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (sqMass_le_one d)) G.pos.le
    _ ≤ _ := by
      rw [div_le_iff₀ G.pos]
      simpa only [div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_left hm (inv_pos.mpr hp).le

def centered (j : Fin J) : Lp ℝ 2 G.law :=
  G.profiles.b j - (J:ℝ)⁻¹ • ∑ k, G.profiles.b k

theorem centered_norm (j : Fin J) :
    ‖G.centered j‖^2 = (1 - (J:ℝ)⁻¹) * G.bSq := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast G.count
  have hs (i : Fin J) : inner ℝ (G.profiles.b i) (∑ k, G.profiles.b k) = G.bSq := by
    simp [inner_sum, G.b_inner]
  have hs' (i : Fin J) : inner ℝ (∑ k, G.profiles.b k) (G.profiles.b i) = G.bSq := by
    rw [real_inner_comm, hs]
  have hss : inner ℝ (∑ k, G.profiles.b k) (∑ k, G.profiles.b k) = J * G.bSq := by
    rw [sum_inner]
    simp [hs]
  rw [← real_inner_self_eq_norm_sq, centered, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right, hs, hs',
    hss, G.b_inner, if_pos rfl]
  field_simp
  ring

theorem centered_bound (j : Fin J) : ‖G.centered j‖ ≤ 1/√J := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast G.count
  apply le_of_sq_le_sq _ (by positivity)
  rw [G.centered_norm, div_pow, one_pow, Real.sq_sqrt hj.le]
  have h : 0 ≤ G.bSq := by
    have h := G.b_inner j j
    rw [real_inner_self_eq_norm_sq, if_pos rfl] at h
    exact (sq_nonneg _).trans_eq h
  exact (mul_le_of_le_one_left h (by simp)).trans G.bSq_bound

theorem centered_rep (j : Fin J) :
    (⇑(G.centered j)) =ᵐ[G.law] fun x => G.b j x - (∑ k, G.b k x)/J := by
  have hs (s : Finset (Fin J)) : (⇑(∑ k ∈ s, G.profiles.b k)) =ᵐ[G.law]
      fun x => ∑ k ∈ s, G.b k x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact Lp.coeFn_zero _ _ _
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact (Lp.coeFn_add _ _).trans ((G.b_mem i).coeFn_toLp.add ih)
  refine (Lp.coeFn_sub _ _).trans ?_
  have h := (Lp.coeFn_smul (J:ℝ)⁻¹ (∑ k, G.profiles.b k)).trans
    ((hs univ).const_smul (J:ℝ)⁻¹)
  refine (((G.b_mem j).coeFn_toLp).sub h).trans ?_
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

end Grid

namespace BoundaryFamily
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : Model d J μ}
  (F : BoundaryFamily P)

def slopeVector (j : Fin J) : Lp ℝ 2 P.G.law :=
  (P.ν * F.δ / (2*P.V)) • P.G.centered j +
    (c₀ P.G.bound * P.ν * F.δ / (√J * P.V)) • P.G.profiles.u (some j)

theorem slope_rep (j : Fin J) : (⇑(F.slopeVector j)) =ᵐ[P.G.law] F.slope j := by
  unfold slopeVector
  refine (Lp.coeFn_add _ _).trans ?_
  exact ((Lp.coeFn_smul _ _).trans ((P.G.centered_rep j).const_smul _)).add
    ((Lp.coeFn_smul _ _).trans ((P.G.u_mem (some j)).coeFn_toLp.const_smul _))

theorem slope_norm (j : Fin J) : ‖F.slopeVector j‖ ≤
    (1/2 + c₀ P.G.bound) * P.ν * F.δ / (√J * P.V) := by
  have hν := P.ν₀
  have hδ := F.δ_pos
  have hV := P.V₀
  have hJ := P.G.count
  have hc := c₀_pos P.G.bound
  unfold slopeVector
  apply le_trans (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity), abs_of_pos (by positivity),
    P.G.profiles.orthonormal.norm_eq_one, mul_one]
  apply le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (P.G.centered_bound j) (by positivity : 0 ≤ P.ν*F.δ/(2*P.V))) _)
  ring_nf
  exact le_rfl

theorem slope_second (j : Fin J) : ∫ w, F.slope j w ^ 2 ∂P.G.law ≤
    (1/2 + c₀ P.G.bound)^2 * P.ν^2 * F.δ^2 / (J * P.V^2) := by
  have he : ∫ w, F.slope j w ^ 2 ∂P.G.law = ‖F.slopeVector j‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [F.slope_rep j] with x hx
    rw [Real.inner_apply, hx, pow_two]
  rw [he]
  have h := pow_le_pow_left₀ (norm_nonneg _) (F.slope_norm j) 2
  simpa only [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ J)] using h

end BoundaryFamily
end AHT.LowerBound
