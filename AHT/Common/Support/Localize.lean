import AHT.Common.Support.Blocks
import AHT.Common.Support.Energy

/-! Restriction of all elements of the upper sieve to free local
spaces, and extension of each local test column into the lower sieve. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open AHT.Common.Pairing.Tree AHT.Common.Kernel
open scoped RealInnerProductSpace
namespace AHT.Common.Support

open Spline BRS Submodule
variable {ι : Type} {d κ u n l L : ℕ}
    (e : ι ≃ (Fin d → Fin (2^u))) (hu : 1 < 2^u)

include hu in
theorem coord_rescale (p : Fin l → ι) :
    inCell e (List.ofFn p) = rescale (number e p) := by
  funext x i
  rw [number_coord e hu,rescale,Nat.cast_pow,Nat.cast_ofNat]

theorem part_rep (p : Fin l → ι) (f : C(Point d,ℝ)) :
    ⇑(part e hu (List.ofFn p) (cubeRep d f)) =ᵐ[uniformCube d] f ∘ rescale (number e p) := by
  refine (part_ae e hu _ _).trans ?_
  rw [← coord_rescale e hu]
  exact (inCell_preserves_null e hu _).ae_eq (embed_ae isCompact_Icc _)

variable [NeZero κ] (O : BRS.Order κ d)

theorem part_free (p : Fin l → ι) (hf : Walsh.Fits κ L (free κ d (u*l) (O.cutoff n)))
    {x : CubeL2 d} (hx : x ∈ (brs O).upper n) :
    part e hu (List.ofFn p) x ∈ Walsh.space κ L (free κ d (u*l) (O.cutoff n)) := by
  obtain ⟨f,rfl,hf⟩ := Walsh.restrict_free O hf hx
  obtain ⟨c,hc⟩ := hf (number e p)
  let U := free κ d (u*l) (O.cutoff n)
  let g := ∑ i, c i • Walsh.column κ L (Walsh.word U i)
  have he : part e hu (List.ofFn p) (cubeRep d f) = cubeRep d g := by
    apply Lp.ext
    have h : ∀ᵐ z ∂uniformCube d, z ∈ cube d := ae_restrict_mem measurableSet_Icc
    have hg : ⇑(cubeRep d g) =ᵐ[uniformCube d] g := embed_ae isCompact_Icc _
    filter_upwards [part_rep e hu p f,hg,h] with z hz ha hb
    rw [hz,ha,Function.comp_apply,hc z hb]
    unfold g
    rw [ContinuousMap.sum_apply]
    rfl
  rw [he]
  apply (mem_span_range_iff_exists_fun ℝ).mpr
  exact ⟨c,by simp only [g,map_sum,map_smul,Walsh.basis,U]⟩

variable [Fintype ι]

theorem part_test (p : Fin l → ι) (hn : 0 < O.cutoff n)
    (hf : Walsh.Fits κ L (BRS.test κ d (u*l) (O.cutoff n-1)))
    (i : Fin (BRS.test κ d (u*l) (O.cutoff n-1)).card) :
    ∃ x ∈ (brs O).lower n,
      part e hu (List.ofFn p) x = Walsh.basis κ L (BRS.test κ d (u*l) (O.cutoff n-1)) i ∧
      ∀ r : Fin l → ι, r ≠ p → part e hu (List.ofFn r) x = 0 := by
  obtain ⟨f,hf,ha,hb⟩ := Walsh.extend_test (number e p) O hf i
  refine ⟨cubeRep d f,(brs O).mono ?_ hf,?_,?_⟩
  · intro a ha
    have : total κ a ≤ O.cutoff n-1 := mem_complete.mp ha
    exact mem_below.mpr (show total κ a < O.cutoff n by omega)
  · apply Lp.ext
    filter_upwards [part_rep e hu p f,Walsh.basis_ae κ L _ i] with z hz ht
    exact hz.trans ((ha z).trans ht.symm)
  · intro r hr
    apply Lp.ext
    have h : ∀ᵐ z ∂uniformCube d, z ∈ cube d := ae_restrict_mem measurableSet_Icc
    have hne : number e p ≠ number e r := fun hs => hr ((numbering e hu l).injective hs).symm
    filter_upwards [part_rep e hu r f,Lp.coeFn_zero ℝ 2 (uniformCube d),h] with z hz ha ht
    exact hz.trans ((hb _ hne z ht).trans ha.symm)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]

theorem part_projection (p : Fin l → ι) (hn : 0 < O.cutoff n)
    (hf : Walsh.Fits κ L (BRS.test κ d (u*l) (O.cutoff n-1))) (x : CubeL2 d)
    {z : CubeL2 d} (hz : z ∈ Walsh.space κ L (BRS.test κ d (u*l) (O.cutoff n-1))) :
    ⟪part e hu (List.ofFn p) x,z⟫ =
      ⟪part e hu (List.ofFn p) ((brs O).lower n |>.starProjection x),z⟫ := by
  classical
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨w,hw,ha,hb⟩ := part_test e hu O p hn hf i
    have he (f : CubeL2 d) : ⟪part e hu (List.ofFn p) f,part e hu (List.ofFn p) w⟫ =
        (Fintype.card ι : ℝ)^l * ⟪f,w⟫ := by
      rw [← part_inner e hu,Finset.sum_eq_single p]
      · intro j _ hj
        rw [hb j hj,inner_zero_right]
      · simp
    rw [← ha,he,he,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hw]
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right,inner_add_right,ha,hb]
  | smul c a _ ha => rw [real_inner_smul_right,real_inner_smul_right,ha]

theorem part_bound (p : Fin l → ι) (hn : 0 < O.cutoff n)
    (hf : Walsh.Fits κ L (BRS.test κ d (u*l) (O.cutoff n-1))) (x : CubeL2 d)
    {z : CubeL2 d} (hz : z ∈ Walsh.space κ L (BRS.test κ d (u*l) (O.cutoff n-1)))
    {b r : ℝ} (hr : ‖z‖ ≤ r)
    (h : b * r^2 ≤ ⟪part e hu (List.ofFn p) x,z⟫) :
    b * r ≤ ‖part e hu (List.ofFn p) ((brs O).lower n |>.starProjection x)‖ := by
  by_cases he : r = 0
  · simp [he]
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne ((norm_nonneg _).trans hr) (Ne.symm he))
  rw [part_projection e hu O p hn hf x hz,sq,← mul_assoc] at h
  exact h.trans (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))

end AHT.Common.Support
