import AHT.Common.Kernel.Rings

/-! Moving the averaged structural spline along a measure-preserving
pairing of the two unit cubes. -/
noncomputable section
open MeasureTheory Filter Set Submodule AHT.LowerBound.Bump AHT.Common.Support
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {d u i j : ℕ}
open ContinuousLinearMap
variable {w : ℕ} {c : ℝ} (F : Iso (uniformCube d) (uniformCube w))

def lift : CubeL2 d →ₗᵢ[ℝ] CubeL2 w :=
  Lp.compMeasurePreservingₗᵢ ℝ F.invFun F.backward

def smooth (d u : ℕ) (c : ℝ) :=
  c • ContinuousLinearMap.id ℝ (CubeL2 d) + (1-c) • (averages d u).starProjection

def transport (u : ℕ) (c : ℝ) := (lift F).toContinuousLinearMap.comp (smooth d u c)

theorem lift_ae (f : CubeL2 d) : ⇑(lift F f) =ᵐ[uniformCube w] f ∘ F.invFun :=
  Lp.coeFn_compMeasurePreserving f F.backward

theorem lift_back (g : CubeL2 w) : lift F (lift F.symm g) = g := by
  apply Lp.ext
  filter_upwards [lift_ae F (lift F.symm g),F.backward.quasiMeasurePreserving.ae
    (lift_ae F.symm g),F.right] with y hy hz hh
  exact hy.trans (hz.trans (congrArg g hh))

theorem lift_inner (f : CubeL2 d) (g : CubeL2 w) :
    ⟪lift F f,g⟫ = ⟪f,lift F.symm g⟫ := by
  have he := (lift F).inner_map_map f (lift F.symm g)
  rwa [lift_back] at he

theorem smooth_norm (d u : ℕ) (hc : c ∈ Icc (0:ℝ) 1) :
    ‖smooth d u c‖ ≤ 1 := by
  apply opNorm_le_bound _ one_pos.le
  intro x
  rw [smooth,add_apply,smul_apply,smul_apply,id_apply,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hc.1,Real.norm_of_nonneg (sub_nonneg.mpr hc.2)]
  linarith [mul_le_mul_of_nonneg_left ((averages d u).norm_starProjection_apply_le x)
    (sub_nonneg.mpr hc.2)]

theorem transport_norm (u : ℕ) (hc : c ∈ Icc (0:ℝ) 1) : ‖transport F u c‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans (mul_le_one₀ (lift F).norm_toContinuousLinearMap_le
    (norm_nonneg _) (smooth_norm _ _ hc))

end AHT.Common.Kernel
