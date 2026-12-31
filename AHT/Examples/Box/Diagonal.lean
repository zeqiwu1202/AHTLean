import AHT.Examples.Box.Volume

/-! Each side of the rectangle has its own midpoint and half-width. -/
open MeasureTheory AHT.LowerBound Real
noncomputable section
namespace AHT.Examples.Box
open Bump FourierSpace Spectrum
variable {d : ℕ} {p : ℝ}

structure Sides (d : ℕ) where
  z : Point d
  a : Point d
  pos : ∀ i, 0 < a i

variable (B : Sides d)

def diagonal : Aut d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun i => B.a i * x i
      invFun := fun y => WithLp.toLp 2 fun i => y i / B.a i
      left_inv := fun x => by
        apply PiLp.ext
        intro i
        exact mul_div_cancel_left₀ _ (B.pos i).ne'
      right_inv := fun y => by
        apply PiLp.ext
        intro i
        exact mul_div_cancel₀ _ (B.pos i).ne'
      map_add' := fun x y => by
        apply PiLp.ext
        intro i
        exact mul_add _ _ _
      map_smul' := fun c x => by
        apply PiLp.ext
        intro i
        exact mul_left_comm _ _ _ }

theorem dual (x y : Euclidean d) : inner ℝ (diagonal B x) y = inner ℝ x (diagonal B y) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Real.inner_apply]
  change (B.a i * x i) * y i = x i * (B.a i * y i)
  ring

def fromCube (x : Point d) (i : Fin d) : ℝ := B.z i + B.a i * x i
def toCube (x : Point d) (i : Fin d) : ℝ := (x i - B.z i) / B.a i

theorem inverse (x : Point d) : fromCube B (toCube B x) = x := by
  ext i
  rw [fromCube,toCube,mul_div_cancel₀ _ (B.pos i).ne',add_sub_cancel]

end AHT.Examples.Box
