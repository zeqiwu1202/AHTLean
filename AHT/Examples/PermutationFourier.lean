import AHT.Examples.Tensor
import AHT.Examples.FlatGeometry

/-! Permuting coordinate axes preserves the structural Sobolev norm. -/

open MeasureTheory AHT.LowerBound FourierTransform
noncomputable section
namespace AHT.Examples.Domain
open Bump Geometry

variable {m : ℕ}

theorem reindex_at (a : Equiv.Perm (Fin m)) (x : Point m) (i : Fin m) :
    reindex a x i = x (a.symm i) := by
  have h : reindex a x (a (a.symm i)) = x (a.symm i) :=
    MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  rwa [Equiv.apply_symm_apply] at h

def permute (a : Equiv.Perm (Fin m)) : Point m ≃L[ℝ] Point m := by
  apply LinearEquiv.toContinuousLinearEquiv
  refine (reindex a).toEquiv.toLinearEquiv (R := ℝ) ⟨?_,?_⟩
  · intro x y
    change reindex a (x+y) = reindex a x + reindex a y
    funext i
    simp only [reindex_at,Pi.add_apply]
  intro c x
  change reindex a (c • x) = c • reindex a x
  funext i
  simp only [reindex_at,Pi.smul_apply]

def permuteE (a : Equiv.Perm (Fin m)) : Euclidean m ≃ᵐ Euclidean m :=
  ((coordinates m).toHomeomorph.toMeasurableEquiv.trans (reindex a)).trans
    (coordinates m).symm.toHomeomorph.toMeasurableEquiv

theorem permuteE_coord (a : Equiv.Perm (Fin m)) (x : Euclidean m) :
    (permuteE a x).ofLp = reindex a x.ofLp := rfl

theorem permuteE_volume (a : Equiv.Perm (Fin m)) :
    MeasurePreserving (permuteE a) volume volume :=
  (PiLp.volume_preserving_toLp (Fin m)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) a).comp
      (PiLp.volume_preserving_ofLp (Fin m)))

theorem permuteE_inner (a : Equiv.Perm (Fin m)) (x y : Euclidean m) :
    inner ℝ (permuteE a x) (permuteE a y) = inner ℝ x y := by
  simp only [PiLp.inner_apply,permuteE_coord,reindex_at]
  exact Equiv.sum_comp a.symm (fun i => inner ℝ (x.ofLp i) (y.ofLp i))

theorem permuteE_norm (a : Equiv.Perm (Fin m)) (x : Euclidean m) :
    ‖permuteE a x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using permuteE_inner a x x

theorem permute_transform (a : Equiv.Perm (Fin m)) (f : Point m → ℝ) (x : Euclidean m) :
    transform (f ∘ reindex a) x = transform f (permuteE a x) := by
  unfold transform
  rw [Real.fourier_eq,Real.fourier_eq]
  conv_rhs => rw [← (permuteE_volume a).integral_comp (permuteE a).measurableEmbedding]
  simp only [Function.comp_apply,permuteE_coord,permuteE_inner]

theorem permute_norm (a : Equiv.Perm (Fin m)) (f : Point m → ℝ) (p : ℝ) :
    fourierNorm p (f ∘ reindex a) = fourierNorm p f := by
  unfold fourierNorm
  rw [← (permuteE_volume a).integral_comp (permuteE a).measurableEmbedding
    (fun x => Bump.weight p x * spectral f x)]
  change √(∫ x, Bump.weight p x * ‖transform (f ∘ reindex a) x‖ ^ 2) = _
  simp only [Bump.weight,permuteE_norm,permute_transform]
  rfl

end AHT.Examples.Domain
