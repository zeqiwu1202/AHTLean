import AHT.Common.Geometry.Blend

/-! Spectral attenuation on a countable orthonormal family, including estimates
on subspaces which need not split as sums of eigenspaces. -/
noncomputable section
open ContinuousLinearMap Module Filter Topology
open scoped RealInnerProductSpace
namespace AHT.Common.Geometry
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]

structure Damping (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  φ : ℕ → H
  orth : Orthonormal ℝ φ
  r : ℕ → ℝ
  pos : ∀ i, 0 < r i
  le : ∀ i, r i ≤ 1

namespace Damping
variable (d : Damping H)

def coeff (x : H) (i : ℕ) := (1-d.r i) * ⟪d.φ i,x⟫

theorem series (x : H) : Summable (fun i => d.coeff x i • d.φ i) := by
  refine (d.orth.orthogonalFamily.summable_iff_norm_sq_summable (d.coeff x)).mpr
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (d.orth.inner_products_summable x))
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [coeff,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (d.le _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [d.pos i])

def applyD (x : H) := x - ∑' i, d.coeff x i • d.φ i

theorem limit (x : H) :
    Tendsto (fun s : Finset ℕ => x - ∑ i ∈ s, d.coeff x i • d.φ i)
      atTop (𝓝 (d.applyD x)) :=
  tendsto_const_nhds.sub (d.series x).hasSum

omit [CompleteSpace H] in
theorem pythagoras (x : H) (s : Finset ℕ) :
    ‖x - ∑ i ∈ s, d.coeff x i • d.φ i‖^2 =
      ‖x‖^2 - ∑ i ∈ s, (1-d.r i^2)*⟪d.φ i,x⟫^2 := by
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq (∑ i ∈ s, _),d.orth.inner_sum,
    inner_sum,Finset.mul_sum]
  simp only [conj_trivial,real_inner_smul_right]
  have h : ∑ i ∈ s, (1-d.r i^2)*⟪d.φ i,x⟫^2 =
      (∑ i ∈ s, 2*(d.coeff x i * ⟪x,d.φ i⟫)) - ∑ i ∈ s, d.coeff x i * d.coeff x i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold coeff
    rw [real_inner_comm x]
    ring
  rw [h]
  ring

theorem norm_le (x : H) : ‖d.applyD x‖ ≤ ‖x‖ := by
  refine le_of_tendsto (d.limit x).norm (Eventually.of_forall fun s => ?_)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [d.pythagoras]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (d.pos i).le (d.le i))) (sq_nonneg _))

theorem norm_ge (x : H) {l : ℝ} (hl : l ≤ 1) (hl' : 0 ≤ l)
    (h : ∀ i, ⟪d.φ i,x⟫ ≠ 0 → l ≤ d.r i) : l * ‖x‖ ≤ ‖d.applyD x‖ := by
  refine ge_of_tendsto (d.limit x).norm (Eventually.of_forall fun s => ?_)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [d.pythagoras,mul_pow]
  have he : ∑ i ∈ s, (1-d.r i^2)*⟪d.φ i,x⟫^2 ≤ (1-l^2)*‖x‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (d.orth.sum_inner_products_le (s := s) x)
      (sub_nonneg.mpr (pow_le_one₀ hl' hl)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs,sq_abs]
    by_cases hi : ⟪d.φ i,x⟫ = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ hl' (h i hi) _) _) (sq_nonneg _)
  linarith

def op : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := d.applyD
      map_add' := by
        intro x y
        unfold applyD
        rw [sub_add_sub_comm, ← (d.series x).tsum_add (d.series y)]
        simp only [coeff,inner_add_right,mul_add,add_smul]
      map_smul' := by
        intro c x
        simp only [applyD,RingHom.id_apply,smul_sub,← (d.series x).tsum_const_smul]
        congr 1
        apply tsum_congr
        intro i
        rw [coeff,coeff,real_inner_smul_right,smul_smul,mul_left_comm] }
    1 (fun x => by rw [one_mul]; exact d.norm_le x)

theorem contraction : ‖d.op‖ ≤ 1 :=
  opNorm_le_bound _ one_pos.le fun x => by rw [one_mul]; exact d.norm_le x

end Damping
end AHT.Common.Geometry
