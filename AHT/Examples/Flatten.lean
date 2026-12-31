import AHT.Examples.CoordinateControl
import AHT.LowerBound.FourierBall

/-! Restriction to a product of coordinate blocks. -/

open AHT.LowerBound MeasureTheory
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Domain
open Bump

variable {m n : ℕ}

theorem left (x : ProductPoint m n) (i : Fin m) :
    flatten m n x (i.castAdd n) = x.1 i := by
  rw [← finSumFinEquiv_apply_left]
  unfold flatten
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem right (x : ProductPoint m n) (i : Fin n) :
    flatten m n x (i.natAdd m) = x.2 i := by
  rw [← finSumFinEquiv_apply_right]
  unfold flatten
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem flat_zero (x : ProductPoint m 0) : flatten m 0 x = x.1 := by
  funext i
  exact left x i

theorem append (x : ProductPoint m n) : flatten m n x = Fin.append x.1 x.2 := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,left,right,
    Fin.append_left,Fin.append_right]

def linear (m n : ℕ) : ProductPoint m n ≃L[ℝ] Point (m+n) := by
  apply LinearEquiv.toContinuousLinearEquiv
  refine (flatten m n).toEquiv.toLinearEquiv (R := ℝ) ⟨?_,?_⟩
  · intro x y
    change flatten m n (x+y) = flatten m n x + flatten m n y
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [left,right]
  · intro c x
    change flatten m n (c • x) = c • flatten m n x
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [left,right]

theorem linear_apply (x : ProductPoint m n) : linear m n x = flatten m n x := rfl
theorem linear_symm (x : Point (m+n)) : (linear m n).symm x = (flatten m n).symm x := rfl

variable {X : Set (ProductPoint m n)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : E →ₗ[ℝ] ProductPoint m n → ℝ} {p : ℝ}

theorem represent (hr : StructuralDomain.restricts X Y p) {g : ProductPoint m n → ℝ}
    (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ e : E, ‖e‖ ≤ fourierNorm p (g ∘ (linear m n).symm) ∧ Y e = X.indicator g := by
  obtain ⟨e,he,h⟩ := hr _ (hd.comp (linear m n).symm.contDiff)
    (hc.comp_homeomorph (linear m n).symm.toHomeomorph)
  refine ⟨e,he,?_⟩
  rw [h]
  apply congrArg _
  funext x
  change g ((linear m n).symm (linear m n x)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem test (hr : StructuralDomain.restricts X Y p) {g : ProductPoint m n → ℝ}
    (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ X) :
    ∃ e : E, Y e = g := by
  obtain ⟨e,_,h⟩ := represent hr hd hc
  refine ⟨e,?_⟩
  rw [h]
  funext x
  by_cases hx : x ∈ X
  · exact Set.indicator_of_mem hx _
  rw [Set.indicator_of_notMem hx]
  exact (image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)).symm

theorem reduced {X : Set (ProductPoint m 0)} {Y : E →ₗ[ℝ] ProductPoint m 0 → ℝ}
    (hr : StructuralDomain.restricts X Y p) {g : Point m → ℝ}
    (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ e : E, ‖e‖ ≤ fourierNorm p g ∧ Y e = X.indicator (g ∘ Prod.fst) := by
  obtain ⟨e,he,h⟩ := hr _ hd hc
  refine ⟨e,he,?_⟩
  rw [h]
  apply congrArg _
  funext x
  simp only [Function.comp_apply,flat_zero]

theorem restricts (hp : ((m+n : ℕ) : ℝ) < 2*p) (hm : 0 < m) :
    StructuralDomain.restricts X (FourierSpace.eval X (flatten m n) hp) p :=
  fun g hg hc => FourierSpace.smooth X (flatten m n) hp (by omega) g hg hc

end AHT.Examples.Domain
