import AHT.Common.Support.Energy

/-! Restricting a shell average to the origin child commutes with
averaging. Every non-origin path stays in one shell. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open AHT.Common.Pairing.Tree AHT.Common.Kernel
open scoped RealInnerProductSpace
namespace AHT.Common.Support

open Submodule
variable {ι : Type} {d u : ℕ} (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)

abbrev shellOne (d u j : ℕ) :=
  indicatorConstLp 2 (ring_meas d u j) (measure_ne_top (uniformCube d) _) (1 : ℝ)

theorem shell_ae (d u j : ℕ) :
    ⇑(shellOne d u j) =ᵐ[uniformCube d] (ringSet d u j).indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

theorem shell_origin (j : ℕ) :
    part e hu [origin e] (shellOne d u (j+1)) = shellOne d u j := by
  apply Lp.ext
  filter_upwards [part_ae e hu [origin e] (shellOne d u (j+1)),
    (inCell_preserves_null e hu [origin e]).ae_eq (shell_ae d u (j+1)),shell_ae d u j]
    with x hx hy hz
  rw [hx,hy,hz]
  change (ringSet d u (j+1)).indicator _ (rescale (e (origin e)) x) = _
  have he : rescale (e (origin e)) x ∈ ringSet d u (j+1) ↔ x ∈ ringSet d u j := by
    rw [ringSet,ringSet,mem_diff,mem_diff,scale_core,scale_core]
  by_cases h : x ∈ ringSet d u j
  · rw [indicator_of_mem h,indicator_of_mem (he.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt he.mp h)]

theorem shell_other (j : ℕ) (i : ι) (hi : i ≠ origin e) :
    part e hu [i] (shellOne d u (j+1)) = 0 := by
  apply Lp.ext
  filter_upwards [part_ae e hu [i] (shellOne d u (j+1)),
    (inCell_preserves_null e hu [i]).ae_eq (shell_ae d u (j+1)),
    ae_open d,Lp.coeFn_zero ℝ 2 (uniformCube d)] with x hx hy hz ht
  rw [hx,hy,ht]
  exact indicator_of_notMem (disjoint_left.mp (ring_disjoint d u (Nat.succ_ne_zero j).symm)
    (off_origin e hu i hi hz)) _

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]

theorem ring_integral (j : ℕ) (f : CubeL2 d) :
    (∫ z in ringSet d u j, part e hu [origin e] f z ∂uniformCube d) =
      (Fintype.card ι : ℝ) * ∫ z in ringSet d u (j+1), f z ∂uniformCube d := by
  classical
  rw [← L2.inner_indicatorConstLp_one (ring_meas _ _ _) (measure_ne_top _ _),
    ← L2.inner_indicatorConstLp_one (ring_meas _ _ _) (measure_ne_top _ _),
    ← part_step e hu,Finset.sum_eq_single (origin e)]
  · rw [shell_origin]
  · intro i _ hi
    rw [shell_other e hu _ i hi,inner_zero_left]
  · simp

theorem part_average [NeZero d] (f : CubeL2 d) :
    part e hu [origin e] ((averages d u).starProjection f) =
      (averages d u).starProjection (part e hu [origin e] f) := by
  have hpos : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at hu
  let A := averages d u
  let p := part e hu [origin e]
  have hn : p (A.starProjection f) ∈ A := by
    apply (Submodule.mem_iInf _).mpr
    intro j
    refine (flat_iff _).mpr ⟨((uniformCube d).real (ringSet d u (j+1)))⁻¹ *
      ∫ z in ringSet d u (j+1), f z ∂uniformCube d,(ae_restrict_iff' (ring_meas _ _ _)).mpr ?_⟩
    have hs := (ae_restrict_iff' (ring_meas _ _ _)).mp (average_on u (j+1) f)
    filter_upwards [part_ae e hu [origin e] (A.starProjection f),
      (inCell_preserves_null e hu [origin e]).ae hs] with x hx hy
    intro h
    exact hx.trans (hy (scale_ring e _ _ h))
  have he (j : ℕ) : (∫ z in ringSet d u j, p (A.starProjection f) z ∂uniformCube d) =
      ∫ z in ringSet d u j, p f z ∂uniformCube d := by
    rw [ring_integral,ring_integral,← L2.inner_indicatorConstLp_one (ring_meas _ _ _)
      (measure_ne_top _ _),← inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr (ring_indicator d u (j+1)),L2.inner_indicatorConstLp_one]
  change p (A.starProjection f) = A.starProjection (p f)
  refine piece_eq hpos fun j => ?_
  have hl := average_on u j (p (A.starProjection f))
  rw [starProjection_eq_self_iff.mpr hn,he] at hl
  filter_upwards [hl,average_on u j (p f)] with x hx hy
  exact hx.trans hy.symm

theorem part_alternative [NeZero d] (p : List ι) (f : CubeL2 d) :
    part e hu p ((averages d u).starProjection f) =
      (averages d u).starProjection (part e hu p f) ∨
    ∃ a : ℝ, ∀ᵐ x ∂uniformCube d, part e hu p ((averages d u).starProjection f) x = a := by
  induction p generalizing f with
  | nil => exact Or.inl (by rw [part_nil,part_nil])
  | cons i p ih =>
    by_cases hi : i = origin e
    · subst i
      rw [show origin e :: p = [origin e] ++ p from rfl,part_append,part_average,part_append]
      exact ih _
    · right
      have h := (ae_restrict_iff' (ring_meas _ _ _)).mp (average_on u 0 f)
      refine ⟨((uniformCube d).real (ringSet d u 0))⁻¹ *
        ∫ z in ringSet d u 0, f z ∂uniformCube d,?_⟩
      filter_upwards [part_ae e hu (i::p) ((averages d u).starProjection f),
        (inCell_preserves_null e hu (i::p)).ae h,ae_open d] with x hx hy hz
      exact hx.trans (hy (off_origin e hu i hi (inCell_open e hu p hz)))

end AHT.Common.Support
