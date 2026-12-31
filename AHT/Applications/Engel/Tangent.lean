import AHT.Applications.Engel.Enumeration

/-! QR bounds on a coefficient box. A linear term may be transferred
between the penalty plane and each household. The indicator then
restricts the fitted share used in the household bound. -/
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Quantile.Year
variable {n k J : ℕ} (Y : Year n k J) (B : Box k) (τ a : ℝ)
    (u : EuclideanSpace ℝ (Fin J)) (c : Fin k → ℝ)

def slope (j : Fin k) := 2 * Y.weight j * c j

theorem penalty_plane (x : Fin k → ℝ) :
    linear (Y.slope c) x - Y.penalty c ≤ Y.penalty x := by
  rw [linear,penalty,penalty,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold slope
  linarith only [mul_nonneg (Y.nonneg j) (sq_nonneg (x j - c j))]

def planeTerm (i : Fin n) (b : Bool) :=
  a * (2 * ⟪u,Y.contribution τ i b⟫ / (n:ℝ)) +
    (1 - a) * Y.diagonalTerm τ i b

theorem moment_plane (b : Fin n → Bool) (ha : 0 ≤ a) :
    (∑ i, Y.planeTerm τ a u i (b i)) - a * (‖u‖^2 / (n:ℝ)) ≤
      Y.combined τ a b := by
  have h : 2 * ⟪u,Y.aggregate τ b⟫ - ‖u‖^2 ≤ ‖Y.aggregate τ b‖^2 := by
    linarith only [norm_sub_sq_real u (Y.aggregate τ b),
      sq_nonneg ‖u - Y.aggregate τ b‖]
  have h' := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)) ha
  rw [sub_div,mul_sub,aggregate,inner_sum] at h'
  simp only [planeTerm,sum_add_distrib,← mul_sum,← sum_div,combined,Q,D,aggregate]
  linarith only [h']

/-- A signed price on each fitted share. A zero price gives the separate
minima of the penalty plane and the household terms. -/
def cap (i : Fin n) (p : ℝ) (b : Bool) :=
  if 0 ≤ p then p * (if b then B.upper (Y.design i) else Y.y i)
  else p * (if b then Y.y i else B.lower (Y.design i))

theorem cap_le {x} (hx : B.Contains x) (i : Fin n) (p : ℝ) :
    p * linear (Y.design i) x ≤ Y.cap B i p (Y.indicator x i) := by
  obtain ⟨hl,hu⟩ := Box.bounds hx (Y.design i)
  unfold cap
  by_cases h : Y.y i ≤ linear (Y.design i) x
  · simp only [indicator,decide_eq_true h,if_true]
    split
    · exact mul_le_mul_of_nonneg_left hu (by assumption)
    · exact mul_le_mul_of_nonpos_left h (by linarith)
  · simp only [indicator,decide_eq_false h,Bool.false_eq_true,if_false]
    split
    · exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (by assumption)
    · exact mul_le_mul_of_nonpos_left hl (by linarith)

variable (p : Fin n → ℝ)

def tilted (j : Fin k) := Y.slope c j + ∑ i, p i * Y.design i j

theorem tilt_identity (x : Fin k → ℝ) :
    linear (Y.tilted c p) x =
      linear (Y.slope c) x + ∑ i, p i * linear (Y.design i) x := by
  simp only [linear,tilted,add_mul,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => p i * (Y.design i j * x j))]

def qrPlane :=
  B.lower (Y.tilted c p) - Y.penalty c +
    (∑ i, Y.least B i (fun b => Y.planeTerm τ a u i b - Y.cap B i (p i) b)) -
    a * (‖u‖^2 / (n:ℝ))

theorem qrPlane_le {x} (hx : B.Contains x) (ha : 0 ≤ a) :
    Y.qrPlane B τ a u c p ≤ Y.objective τ a x := by
  have h := (Box.bounds hx (Y.tilted c p)).1
  rw [tilt_identity] at h
  have hh : (∑ i, Y.least B i (fun b => Y.planeTerm τ a u i b - Y.cap B i (p i) b)) ≤
      ∑ i, (Y.planeTerm τ a u i (Y.indicator x i) - p i * linear (Y.design i) x) :=
    sum_le_sum fun i _ => (Y.least_le B x hx i
      (fun b => Y.planeTerm τ a u i b - Y.cap B i (p i) b)).trans
      (sub_le_sub_left (Y.cap_le B hx i (p i)) _)
  rw [sum_sub_distrib] at hh
  unfold qrPlane objective
  linarith only [hh,h,Y.penalty_plane c x,Y.moment_plane τ a u (Y.indicator x) ha]

def clippedPlane :=
  max 0 (B.lower (Y.slope c) - Y.penalty c) +
    (∑ i, Y.least B i (Y.planeTerm τ a u i)) - a * (‖u‖^2 / (n:ℝ))

theorem clipped_plane_le {x} (hx : B.Contains x) (ha : 0 ≤ a) :
    Y.clippedPlane B τ a u c ≤ Y.objective τ a x := by
  have hp : max 0 (B.lower (Y.slope c) - Y.penalty c) ≤ Y.penalty x :=
    max_le (sum_nonneg fun j _ => mul_nonneg (Y.nonneg j) (sq_nonneg (x j)))
      ((sub_le_sub (Box.bounds hx (Y.slope c)).1 le_rfl).trans (Y.penalty_plane c x))
  have hm := sum_le_sum (s := univ) fun i _ =>
    Y.least_le B x hx i (Y.planeTerm τ a u i)
  unfold clippedPlane objective
  rw [add_sub_assoc]
  exact add_le_add hp ((sub_le_sub hm le_rfl).trans
    (Y.moment_plane τ a u (Y.indicator x) ha))

def qr := max (Y.clippedPlane B τ a u c) (Y.qrPlane B τ a u c p)

theorem qr_le {x} (hx : B.Contains x) (ha : 0 ≤ a) :
    Y.qr B τ a u c p ≤ Y.objective τ a x :=
  max_le (Y.clipped_plane_le B τ a u c hx ha) (Y.qrPlane_le B τ a u c p hx ha)

end AHT.Applications.Engel.Quantile.Year
