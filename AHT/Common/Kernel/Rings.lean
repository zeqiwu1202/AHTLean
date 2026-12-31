import AHT.Common.Kernel.Flat

/-! Averaging on the disjoint origin shells. No division by a positive
measure is required for null shells. -/
noncomputable section
open Function MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}

def core (d u j : ℕ) : Set (Point d) := Icc 0 (fun _ => ((2:ℝ)^(u*j))⁻¹)
def ringSet (d u j : ℕ) := core d u j \ core d u (j+1)

theorem core_meas (d u j : ℕ) : MeasurableSet (core d u j) := measurableSet_Icc

theorem ring_meas (d u j : ℕ) : MeasurableSet (ringSet d u j) :=
  (core_meas _ _ _).diff (core_meas _ _ _)

theorem core_mono (d u : ℕ) : Antitone (core d u) := by
  intro i j hij
  apply Icc_subset_Icc le_rfl
  intro x
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left u hij))

theorem ring_disjoint (d u : ℕ) : Pairwise (Disjoint on ringSet d u) := by
  intro i j hij
  rcases hij.lt_or_gt with h|h
  · exact disjoint_left.mpr fun _ hi hj => hi.2 (core_mono d u h hj.1)
  · exact disjoint_left.mpr fun _ hi hj => hj.2 (core_mono d u h hi.1)

def averages (d u : ℕ) : Submodule ℝ (CubeL2 d) :=
  ⨅ j : ℕ, flat (uniformCube d) (ringSet d u j)

theorem closed_averages (d u : ℕ) : IsClosed (averages d u : Set (CubeL2 d)) := by
  rw [averages,Submodule.coe_iInf]
  exact isClosed_iInter (fun _ => closed_flat)

instance (d u : ℕ) : CompleteSpace (averages d u) :=
  (closed_averages d u).completeSpace_coe

theorem ring_indicator (d u j : ℕ) :
    indicatorConstLp 2 (ring_meas d u j) (measure_ne_top (uniformCube d) _) (1 : ℝ)
      ∈ averages d u := by
  rw [averages,Submodule.mem_iInf]
  intro i
  apply (flat_iff _).mpr
  refine ⟨if i = j then 1 else 0,?_⟩
  rw [ae_restrict_iff' (ring_meas _ _ _)]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ring_meas d u j)
    (hμs := measure_ne_top (uniformCube d) _) (c := (1:ℝ))] with x hx
  intro hi
  rw [hx]
  split
  · subst i
    exact indicator_of_mem hi _
  · rename_i hij
    exact indicator_of_notMem (disjoint_left.mp (ring_disjoint d u hij) hi) _

theorem average_on (u j : ℕ) (f : CubeL2 d) :
    ∀ᵐ x ∂(uniformCube d).restrict (ringSet d u j), (averages d u).starProjection f x =
      ((uniformCube d).real (ringSet d u j))⁻¹ * ∫ z in ringSet d u j, f z ∂uniformCube d := by
  let A := averages d u
  let μ := uniformCube d
  let E := ringSet d u j
  by_cases h : μ E = 0
  · change ∀ᵐ x ∂μ.restrict E, _
    rw [Measure.restrict_eq_zero.mpr h]
    simp
  obtain ⟨c,hc⟩ := (flat_iff _).mp ((Submodule.mem_iInf _).mp (A.starProjection_apply_mem f) j)
  have he : ∫ z in E, f z ∂μ = μ.real E * c := by
    rw [← L2.inner_indicatorConstLp_one (ring_meas _ _ _) (measure_ne_top _ _),
      ← starProjection_eq_self_iff.mpr (ring_indicator d u j),inner_starProjection_left_eq_right,
      L2.inner_indicatorConstLp_one,integral_congr_ae hc,setIntegral_const,smul_eq_mul]
  have hn : μ.real E ≠ 0 := mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  rw [he,inv_mul_cancel_left₀ hn]
  exact hc

end AHT.Common.Kernel
