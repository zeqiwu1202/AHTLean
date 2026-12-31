import AHT.Common.Kernel.Rings

/-! Disintegration of the uniform cube into countably many finite measures. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}

theorem core_zero (d u : ℕ) : core d u 0 = cube d := by
  simp [core,cube,Pi.one_def]

theorem core_sub (d u j : ℕ) : core d u j ⊆ cube d :=
  (core_mono d u (Nat.zero_le j)).trans_eq (core_zero d u)

theorem ring_volume (d u j : ℕ) :
    (uniformCube d).real (ringSet d u j) ≤ (((2:ℝ)^(u*j))⁻¹)^d := by
  apply le_trans (measureReal_mono (show ringSet d u j ⊆ core d u j from diff_subset))
  rw [uniformCube,measureReal_def,Measure.restrict_apply (core_meas _ _ _),
    inter_eq_left.mpr (core_sub _ _ _),core,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp

theorem exists_ring (hu : 0 < u) {x : Point d} (hx : x ∈ cube d) (hn : x ≠ 0) :
    ∃ j, x ∈ ringSet d u j := by
  classical
  have he : ∃ j, x ∉ core d u j := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hp : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (x i)⁻¹ (by norm_num : (1:ℝ)<2)
    refine ⟨n,fun hh => ?_⟩
    have hl : (x i)⁻¹ < (2:ℝ)^(u*n) := h.trans_le
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hu))
    have hs : ((2:ℝ)^(u*n))⁻¹ < x i := (inv_lt_comm₀ (by positivity) hp).mpr hl
    exact hs.not_ge (hh.2 i)
  have hf := Nat.find_spec he
  cases ha : Nat.find he with
  | zero =>
    rw [ha,core_zero] at hf
    contradiction
  | succ j =>
    rw [ha] at hf
    exact ⟨j,not_not.mp (Nat.find_min he (by omega : j < Nat.find he)),hf⟩

abbrev piece (d u j : ℕ) := (uniformCube d).restrict (ringSet d u j)

theorem ring_cover (d : ℕ) [NeZero d] (hu : 0 < u) :
    ∀ᵐ x ∂uniformCube d, x ∈ ⋃ j, ringSet d u j := by
  have hn : ∀ᵐ x ∂(volume : Measure (Point d)), x ≠ 0 := by simp [ae_iff]
  filter_upwards [show ∀ᵐ x ∂uniformCube d, x ∈ cube d from ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hn] with x hx hn
  exact mem_iUnion.mpr (exists_ring hu hx hn)

theorem piece_sum (d : ℕ) [NeZero d] (hu : 0 < u) :
    Measure.sum (piece d u) = uniformCube d := by
  unfold piece
  rw [← Measure.restrict_iUnion (ring_disjoint _ _) (ring_meas _ _),
    Measure.restrict_eq_self_of_ae_mem (ring_cover d hu)]

theorem piece_ae [NeZero d] (hu : 0 < u) {p : Point d → Prop}
    (h : ∀ j, ∀ᵐ x ∂piece d u j, p x) : ∀ᵐ x ∂uniformCube d, p x := by
  have ha := ae_all_iff.mpr fun j => (ae_restrict_iff' (ring_meas d u j)).mp (h j)
  filter_upwards [ha,ring_cover d hu] with x hx hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact hx j hj

theorem piece_eq [NeZero d] (hu : 0 < u) {f g : CubeL2 d}
    (h : ∀ j, ⇑f =ᵐ[piece d u j] g) : f = g :=
  Lp.ext (piece_ae hu h)

end AHT.Common.Kernel
