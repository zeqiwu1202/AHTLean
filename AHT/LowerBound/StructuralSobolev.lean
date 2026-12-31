import AHT.LowerBound.SobolevSum
import AHT.LowerBound.DerivativeSup
import AHT.LowerBound.LocalBudget

/-! Structural scaling in H^p and C^r, including the fixed auxiliary
function. The bound is independent of the resolution. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound
open Bump

variable {m J r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} (Q : Rectangle μ U) (T : Tiling U J) {s : ℝ}

def localSize (p : ℝ) (r : ℕ) (g : Point m → ℝ) := fourierNorm p g + supNorm r g

namespace Tiling
def structuralShape := Shape.even (T.s/8) (by linarith [T.pos]) m

def structuralBlock : Block T.structuralShape J where
  n := T.n
  pos := T.n_pos
  card := T.card
  a j := T.offset j (1/8)
  disjoint := by
    intro j k hj
    change Disjoint (cell (T.offset j (1/8)) (T.s/8/T.n))
      (cell (T.offset k (1/8)) (T.s/8/T.n))
    rw [show T.s/8/T.n = T.width/8 by unfold width; ring]
    exact Disjoint.mono (T.first_le j) (T.first_le k) (T.disjoint j k hj)

theorem subside : T.structuralBlock.side = T.width/8 := by
  change T.s/8/T.n = T.s/T.n/8
  ring

end Tiling

namespace Rectangle

def coeff (a : Fin J → ℝ) (j : Fin J) := a j * Q.height T

theorem coeff_bound {a : Fin J → ℝ} {z : ℝ} (ha : ∀ j, |a j| ≤ z) (j : Fin J) :
    |Q.coeff T a j| ≤ z * Q.height T := by
  rw [coeff,abs_mul,abs_of_pos (Q.height_pos T)]
  exact mul_le_mul_of_nonneg_right (ha j) (Q.height_pos T).le

theorem series_eq (a : Fin J → ℝ) (b : ℝ) :
    Q.combination T a b =
      fun x => T.structuralBlock.series (Q.coeff T a) x + b * Q.profileAux T x := by
  funext x
  unfold combination Block.series
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Block.bump,dilate,T.subside,coeff,mul_assoc]
  rfl

theorem aux_smooth : ContDiff ℝ ∞ (Q.profileAux T) :=
  contDiff_const.mul (local_smooth _ _)

theorem aux_compact : HasCompactSupport (Q.profileAux T) :=
  (local_compact T.b T.pos).mul_left (f := fun _ => Q.auxHeight T)

def localConstant (s : ℝ) (r : ℕ) :=
  (T.structuralShape.constant (m*s) + T.structuralShape.derivativeConstant r) * Q.height T

def auxConstant (s : ℝ) (r : ℕ) :=
  fourierNorm (m*s) (Q.profileAux T) + supNorm r (Q.profileAux T)

def sizeConstant (s : ℝ) (r : ℕ) := max (Q.localConstant T s r) (Q.auxConstant T s r)

def structuralConstants (s : ℝ) (r : ℕ) :=
  boundaryConstant (T.structuralShape.constant (m*s) * Q.height T)
    (T.structuralShape.derivativeConstant r * Q.height T)
    (fourierNorm (m*s) (Q.profileAux T)) (supNorm r (Q.profileAux T))

theorem structural_norm (hs : 0 ≤ s) (a : Fin J → ℝ) (b z : ℝ)
    (ha : ∀ j, |a j| ≤ z) :
    localSize (m*s) r (Q.combination T a b) ≤
      z * ((T.structuralShape.constant (m*s) * Q.height T) * (J:ℝ)^s +
        (T.structuralShape.derivativeConstant r * Q.height T) * (J:ℝ)^((r:ℝ)/m)) +
      |b| * (fourierNorm (m*s) (Q.profileAux T) + supNorm r (Q.profileAux T)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt T.i.isLt
  have hp := mul_nonneg (Nat.cast_nonneg m) hs
  have ht := Q.height_pos T
  have hr : (r:ℝ) ≤ m*((r:ℝ)/m) := by rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  have hz : 0 ≤ z := (abs_nonneg _).trans (ha ⟨0,T.count⟩)
  have h₁ := T.structuralBlock.scaling_max _ hm hs (mul_nonneg hz ht.le)
    (Q.coeff_bound T ha)
  have h₂ := T.structuralBlock.sup_bound _ hr (mul_nonneg hz ht.le)
    (Q.coeff_bound T ha)
  have he := T.structuralBlock.series_smooth (Q.coeff T a)
  have hg := T.structuralBlock.series_compact (Q.coeff T a)
  rw [Q.series_eq T a b,localSize]
  refine (add_le_add (fourier_triangle hm hp he hg (Q.aux_smooth T) (Q.aux_compact T) b)
    (supNorm_add he hg (Q.aux_smooth T) (Q.aux_compact T) r b)).trans ?_
  linarith only [h₁,h₂]

theorem boundary_size {a : Fin J → ℝ} {b δ η : ℝ}
    (hδ : δ = Resolution.amplitude s η J) (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s)
    (hη : 0 ≤ η) (ha : ∀ j, |a j| ≤ 5*δ/4) (hb : |b| ≤ 13*δ/4) :
    localSize (m*s) r (Q.combination T a b) ≤ 2 * Q.structuralConstants T s r * η := by
  have hm : 0 < m := Nat.zero_lt_of_lt T.i.isLt
  have ht := Q.height_pos T
  have h₁ := fourierNorm_nonneg (m*s) (Q.profileAux T)
  have h₂ := supNorm_nonneg (Q.aux_smooth T) (Q.aux_compact T) r
  refine (Q.structural_norm T hs a b _ ha).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (add_nonneg h₁ h₂))).trans ?_
  exact boundary_local_norm (mul_nonneg (T.structuralShape.constant_nonneg _) ht.le)
    (mul_nonneg (T.structuralShape.derivativeConstant_nonneg _) ht.le) h₁ h₂
    T.count hs ((div_le_iff₀' (by positivity : 0 < (m:ℝ))).mpr hr) hη hδ

theorem size_control (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s) :
    SizeControl Q T (localSize (m*s) r) s (Q.sizeConstant T s r) := by
  have hm : 0 < m := Nat.zero_lt_of_lt T.i.isLt
  have hp := mul_nonneg (Nat.cast_nonneg m) hs
  have ht := Q.height_pos T
  have hc := T.structuralShape.constant_nonneg (m*s)
  have hd := T.structuralShape.derivativeConstant_nonneg r
  refine ⟨le_max_of_le_left (by unfold localConstant; positivity),?_⟩
  intro a b z ha
  have hz : 0 ≤ z := (abs_nonneg _).trans (ha ⟨0,T.count⟩)
  have h₁ := Q.structural_norm (r := r) T hs a b z ha
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast T.count : 1 ≤ (J:ℝ))
    ((div_le_iff₀' (by positivity : 0 < (m:ℝ))).mpr hr)
  refine h₁.trans ?_
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left (Q.localConstant T s r) _) (Real.rpow_nonneg (Nat.cast_nonneg J) s)) hz)
    (mul_le_mul_of_nonneg_right (le_max_right _ (Q.auxConstant T s r)) (abs_nonneg b)))
  unfold localConstant auxConstant
  linarith only [mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ z * T.structuralShape.derivativeConstant r * Q.height T by positivity)]

end Rectangle
end AHT.LowerBound
