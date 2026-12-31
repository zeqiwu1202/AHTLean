import AHT.Examples.ShapePrimitives
import AHT.LowerBound.CoordinateNorm

/-! # Deriving the shape bounds from the paper's coordinate Cʳ norm -/

open MeasureTheory Real Finset AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Shape
open Bump Slutsky

variable {m r k : ℕ} {g : Point m → ℝ} {p δ : ℝ}

theorem axis_eq (i : Fin m) : axis i = LowerBound.axis i := by
  funext j
  simp only [axis,Pi.single_apply,LowerBound.axis,eq_comm]

theorem coordinate_eval (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hk : k ≤ r) (a : Fin k → Fin m) (x : Point m) :
    ‖iteratedFDeriv ℝ k g x (fun i => LowerBound.axis (a i))‖ ≤ coordinateNorm r g := by
  apply le_csSup _ (show _ ∈ {z | ∃ j ≤ r, ∃ b : Fin j → Fin m, ∃ x : Point m,
    ‖iteratedFDeriv ℝ j g x (fun i => LowerBound.axis (b i))‖ = z} from ⟨k,hk,a,x,rfl⟩)
  refine ⟨supNorm r g,?_⟩
  rintro _ ⟨j,hj,b,y,rfl⟩
  exact ((iteratedFDeriv ℝ j g y).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun _ _ => axis_le _))).trans (derivative_le_supNorm hg hc hj y))

theorem coordinate_nonneg (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (r : ℕ) :
    0 ≤ coordinateNorm r g :=
  (norm_nonneg _).trans (coordinate_eval hg hc (Nat.zero_le r) Fin.elim0 0)

theorem partial_bound (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i : Fin m) (x : Point m) :
    |derivative g (axis i) x| ≤ coordinateNorm 1 g := by
  have h := coordinate_eval hg hc (le_refl 1) (fun _ => i) x
  rw [iteratedFDeriv_one_apply,norm_eq_abs] at h
  rw [axis_eq]
  exact h

theorem mixed_bound (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i j : Fin m) (x : Point m) :
    |derivative (derivative g (axis j)) (axis i) x| ≤ coordinateNorm 2 g := by
  have h := coordinate_eval hg hc (le_refl 2) ![i,j] x
  rw [iteratedFDeriv_two_apply,norm_eq_abs] at h
  have hg' := ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr
    (show (1:ℕ∞)+1 ≤ ⊤ from le_top))).differentiable one_ne_zero x)
  have he := fderiv_clm_apply hg' (differentiableAt_const (axis j))
  unfold derivative
  rw [he]
  rw [(hasFDerivAt_const (𝕜 := ℝ) (axis j) x).fderiv]
  simpa [axis_eq] using h

def order : Rule m → ℕ
  | .nonnegativity => 0
  | .monotonicity _ => 1
  | .convexity _ => 2
  | .supermodularity => 2
  | .slutsky .. => 1

theorem controls (a : Rule m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : fourierNorm p g + coordinateNorm (order a) g ≤ δ) :
    Controls g δ a := by
  have h' := (le_add_of_nonneg_left (fourierNorm_nonneg p g)).trans h
  have hb (i : Fin m) (x : Point m) := partial_bound hg hc i x
  have hm (i j : Fin m) (x : Point m) := mixed_bound hg hc i j x
  cases a with
  | nonnegativity => trivial
  | monotonicity i => exact fun x => (hb i x).trans h'
  | convexity i => exact fun x => (hm i i x).trans h'
  | supermodularity => exact fun i j _ x => (hm i j x).trans h'
  | slutsky i j => exact ⟨fun x => (hb i x).trans h', fun x => (hb j x).trans h'⟩

end AHT.Examples.Shape
