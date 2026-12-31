import AHT.Common.Pairing.RingCells
import AHT.Common.Pairing.Affine
import AHT.Common.Kernel.Cover

/-! # Local forms of the mixed projection at the origin -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory Set Submodule AHT.Common.Support AHT.Common.Kernel AHT.LowerBound.Bump Tree
open scoped RealInnerProductSpace

variable {d u s n : ℕ} {ι : Type} {c : ℝ} {f : Point d → ℝ}

theorem Admissible.memLp (h : Admissible f) : MemLp f 2 (uniformCube d) := by
  obtain ⟨hm,C,hC⟩ := h
  exact MemLp.of_bound hm.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx)

def Admissible.l2 (h : Admissible f) : CubeL2 d := h.memLp.toLp f

theorem Admissible.coe_l2 (h : Admissible f) :
    ⇑h.l2 =ᵐ[uniformCube d] f := h.memLp.coeFn_toLp

def mixed (u : ℕ) (c : ℝ) (v : CubeL2 d) :=
  c • v + (1-c) • (averages d u).starProjection v

theorem mixed_apply (u : ℕ) (c : ℝ) (v : CubeL2 d) :
    ∀ᵐ x ∂uniformCube d, mixed u c v x =
      c * v x + (1-c) * (averages d u).starProjection v x := by
  let w := (averages d u).starProjection v
  filter_upwards [Lp.coeFn_add (c • v) ((1-c) • w),Lp.coeFn_smul c v,Lp.coeFn_smul (1-c) w]
    with x hx hy hz
  exact hx.trans (congrArg₂ (·+·) hy hz)

theorem average_bounded [NeZero d] (hu : 0 < u) (v : CubeL2 d) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ᵐ x ∂uniformCube d, ‖v x‖ ≤ C) :
    ∀ᵐ x ∂uniformCube d, ‖(averages d u).starProjection v x‖ ≤ C := by
  refine piece_ae hu fun j => ?_
  filter_upwards [average_on u j v] with x hx
  have h := norm_setIntegral_le_of_norm_le_const_ae
    (measure_lt_top (uniformCube d) (ringSet d u j)) (ae_restrict_of_ae hv)
  rw [hx,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤
    ((uniformCube d).real (ringSet d u j))⁻¹)]
  by_cases he : (uniformCube d).real (ringSet d u j) = 0
  · simpa [he] using hC
  · refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤
      ((uniformCube d).real (ringSet d u j))⁻¹)).trans_eq ?_
    rw [mul_comm C,inv_mul_cancel_left₀ he]

theorem one_mem_average (u : ℕ) (v : CubeL2 d) (hv : ∀ᵐ x ∂uniformCube d, v x = 1) :
    v ∈ averages d u := by
  rw [averages,Submodule.mem_iInf]
  exact fun _ => (flat_iff v).mpr ⟨1,ae_restrict_of_ae hv⟩

theorem mixed_one (u : ℕ) (c : ℝ) (v : CubeL2 d) (hv : ∀ᵐ x ∂uniformCube d, v x = 1) :
    mixed u c v = v := by
  rw [mixed,starProjection_eq_self_iff.mpr (one_mem_average u v hv),← add_smul,
    show c+(1-c)=1 by ring,one_smul]

theorem mixed_integral (u : ℕ) (c : ℝ) (v : CubeL2 d) :
    (∫ x, mixed u c v x ∂uniformCube d) = ∫ x, v x ∂uniformCube d := by
  let z := indicatorConstLp 2 (MeasurableSet.univ (α := Point d))
    (measure_ne_top (uniformCube d) _) (1:ℝ)
  have hz : ∀ᵐ x ∂uniformCube d, z x = 1 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top (uniformCube d) _) (c := (1:ℝ))] with x hx
    exact hx.trans (indicator_of_mem (mem_univ x) _)
  have hi (w : CubeL2 d) : ⟪z,w⟫ = ∫ x, w x ∂uniformCube d := by
    unfold z; rw [L2.inner_indicatorConstLp_one,setIntegral_univ]
  rw [← hi,← hi,mixed,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    ← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (one_mem_average u z hz)]
  ring

theorem mixed_representative [NeZero d] (hu : 0 < u) (c : ℝ) (hf : Admissible f) :
    ∃ g : Point d → ℝ, Admissible g ∧ ⇑(mixed u c hf.l2) =ᵐ[uniformCube d] g := by
  obtain ⟨C,hC⟩ := hf.2
  let v := hf.l2
  let w := mixed u c v
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  have hv : ∀ᵐ x ∂uniformCube d, ‖v x‖ ≤ C := by
    filter_upwards [hf.coe_l2,ae_restrict_mem (μ := volume) (measurableSet_Icc
      (a := (0 : Point d)) (b := 1))] with x hx hy
    exact (congrArg norm hx).trans_le (hC x hy)
  let D := ‖c‖ * C + ‖1-c‖ * C
  have hd : 0 ≤ D := by unfold D; positivity
  have hw : ∀ᵐ x ∂uniformCube d, ‖w x‖ ≤ D := by
    filter_upwards [mixed_apply u c v,hv,average_bounded hu v hp hv] with x hx hy hz
    unfold w
    rw [hx]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  let S := {x | ‖w x‖ ≤ D}
  have hs : MeasurableSet S :=
    measurableSet_le (Lp.stronglyMeasurable w).measurable.norm measurable_const
  refine ⟨S.indicator w,⟨(Lp.stronglyMeasurable w).measurable.indicator hs,D,fun x _ => ?_⟩,?_⟩
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hx
    · rw [indicator_of_notMem hx,norm_zero]
      exact hd
  · exact hw.mono fun _ hx => (indicator_of_mem (show _ ∈ S from hx) _).symm

end
end AHT.Common.Pairing.Grid
