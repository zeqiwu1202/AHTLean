import AHT.Common.Kernel.Bilinear

/-! Every leading block through N+1 is diagonal with positive entries,
and all contrasts above this cutoff are annihilated. -/
noncomputable section
open MeasureTheory Filter Set AHT.LowerBound.Bump AHT.Common.Support AHT.Common.Spline
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {κ d k w n : ℕ} [NeZero κ] [NeZero k] (X : BRS.Order κ d)
    (W : BRS.Order k w) (N : ℕ) (δ : ℝ)
open AHT.Spectral AHT.Common.Geometry ContinuousLinearMap

theorem col_coordinate {n : ℕ} (i : Fin n) (x : BRS.Coords n) :
    ⟪col X i,(brs X).frame n x⟫ = x i :=
  ((brs X).orth_col n).inner_right_fintype (fun j => x j) i

theorem col_range {n i : ℕ} (hi : i < n) :
    col X i ∈ Set.range ((brs X).frame n) := by
  rw [BRS.Dictionary.range_frame]
  exact Submodule.subset_span ⟨X.e i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi),rfl⟩

variable {X W N δ} (h : Balanced (uniformCube w) (uniformCube d) (density X W N δ))

omit [NeZero κ] [NeZero k] in
theorem patch_norm : ‖patch h‖ ≤ 1 :=
  operator.contraction _ _

omit [NeZero κ] in
theorem diagonal {i : ℕ} (hi : i < N+1) (f : CubeL2 d) :
    ⟪patch h f,col W i⟫ = coeff δ i * ⟪col X i,f⟫ := by
  rw [patch_inner, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · have he : ⟪col W i,col W i⟫ = 1 :=
      (orthonormal_iff_ite.mp (column_orth W) i i).trans (if_pos rfl)
    rw [he,one_mul]
  · intro j _ hj
    have he : ⟪col W j,col W i⟫ = 0 := (column_orth W).inner_eq_zero hj
    rw [he,zero_mul,mul_zero]

theorem leading_regular (hp : 0 < δ) (hn : n ≤ N+1) :
    Function.Injective (compress ((brs X).frame n) ((brs W).frame n) (patch h)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  ext i
  have hh : coeff δ i ≠ 0 := by unfold coeff; split <;> positivity
  obtain ⟨y,hy⟩ := col_range W i.isLt
  have he := congrArg (fun z : BRS.Coords n => ⟪z,y⟫) hx
  change ⟪adjoint (synth ((brs W).frame n)) (patch h ((brs X).frame n x)),y⟫ = ⟪(0:BRS.Coords n),y⟫ at he
  rw [adjoint_inner_left,inner_zero_left] at he
  change ⟪patch h ((brs X).frame n x),(brs W).frame n y⟫ = 0 at he
  rw [hy,diagonal h (i.isLt.trans_le hn),col_coordinate] at he
  exact (mul_eq_zero.mp he).resolve_left hh

omit [NeZero k] in
theorem kill [NeZero d] {s : BRS.Levels} (z : BRS.Contrasts (brs X) s)
    (hs : N+1 ≤ s.volume d 0) (i : ℕ) : patch h (z.φ i) = 0 := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_zero_left,patch_inner]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨x,hx⟩ := col_range X (Finset.mem_range.mp hj)
  have he : ⟪z.φ i,col X j⟫ = 0 := by
    rw [← hx]
    by_contra hn
    have hu : s.volume d i < N+1 := X.scale_le (Nat.succ_pos N)
      (z.complete_mem ((brs X).in_upper _ _) hn)
    have hvol : s.volume d 0 ≤ s.volume d i := by
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.mul_le_mul_right
      simp [BRS.Levels.depth]
    exact hu.not_ge (hs.trans hvol)
  rw [real_inner_comm (z.φ i),he,mul_zero,mul_zero]

end AHT.Common.Kernel
