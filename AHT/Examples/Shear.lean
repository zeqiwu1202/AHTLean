import AHT.Examples.Axes
import AHT.Examples.LocalGeometry

/-! A volume-preserving frequency substitution for single-index links.
The sign vector is used instead of a moving orthonormal frame. -/

open MeasureTheory AHT.LowerBound Finset
noncomputable section
namespace AHT.Examples.SingleIndex
open Bump Spectrum

variable {m n d : ℕ} {β : Point d} {σ : ℝ}

def reflect (a : ℝ) : Point 1 ≃ᵐ Point 1 :=
  if a = 1 then MeasurableEquiv.refl _ else MeasurableEquiv.neg _

theorem reflect_volume (a : ℝ) : MeasurePreserving (reflect a) volume volume := by
  unfold reflect
  split
  · exact MeasurePreserving.id _
  exact Measure.measurePreserving_neg _

theorem reflect_at {a : ℝ} (ha : |a| = 1) (x : Point 1) : reflect a x 0 = a * x 0 := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with h|h
  · rw [h,reflect,if_pos rfl,one_mul]
    rfl
  rw [h,reflect,if_neg (by norm_num),neg_one_mul]
  rfl

def shear {f : Point m → Point n} (hf : Measurable f) :
    ProductPoint m n ≃ᵐ ProductPoint m n where
  toFun x := (x.1,x.2 - f x.1)
  invFun x := (x.1,x.2 + f x.1)
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))

theorem shear_volume {f : Point m → Point n} (hf : Measurable f) :
    MeasurePreserving (shear hf) volume volume :=
  (MeasurePreserving.id (volume : Measure (Point m))).skew_product
    (g := fun x y => y - f x) (measurable_snd.sub (hf.comp measurable_fst))
    (Filter.Eventually.of_forall fun x => (measurePreserving_sub_right volume (f x)).map_eq)

def tail (e : Axes 1 n d) (v : Point d) (i : Fin n) := v (e (.inr i))

def sumTail (e : Axes 1 n d) (v : Point d) (x : Point n) (_ : Fin 1) :=
  ∑ i, x i * tail e v i

theorem sumTail_meas (e : Axes 1 n d) (v : Point d) : Measurable (sumTail e v) := by
  unfold sumTail
  fun_prop

def tangent (e : Axes 1 n d) (β : Point d) (σ : ℝ) (q : Point 1) (i : Fin n) :=
  -σ * q 0 * tail e β i

theorem tangent_meas (e : Axes 1 n d) (β : Point d) (σ : ℝ) :
    Measurable (tangent e β σ) := by
  unfold tangent
  fun_prop

def rotate (e : Axes 1 n d) (β : Point d) (σ : ℝ) :
    ProductPoint 1 n ≃ᵐ ProductPoint 1 n :=
  ((((MeasurableEquiv.prodCongr (reflect (-center β σ (e (.inl 0)))) (MeasurableEquiv.refl _)
    ).trans (MeasurableEquiv.prodComm)).trans (shear (sumTail_meas e (center β σ)))).trans
    (MeasurableEquiv.prodComm)).trans (shear (tangent_meas e β σ))

theorem rotate_volume (e : Axes 1 n d) (β : Point d) (σ : ℝ) :
    MeasurePreserving (rotate e β σ) volume volume :=
  (shear_volume (tangent_meas e β σ)).comp (Measure.measurePreserving_swap.comp
    ((shear_volume (sumTail_meas e (center β σ))).comp (Measure.measurePreserving_swap.comp
      ((reflect_volume _).prod (MeasurePreserving.id _)))))

def dual (e : Axes 1 n d) (β : Point d) (σ : ℝ) :
    Euclidean d ≃ᵐ Euclidean 1 × Euclidean n :=
  (((coordinates d).toHomeomorph.toMeasurableEquiv.trans (rearrange e).symm).trans
    (rotate e β σ)).trans (MeasurableEquiv.prodCongr
      (coordinates 1).symm.toHomeomorph.toMeasurableEquiv
      (coordinates n).symm.toHomeomorph.toMeasurableEquiv)

theorem dual_volume (e : Axes 1 n d) (β : Point d) (σ : ℝ) :
    MeasurePreserving (dual e β σ) volume (volume.prod volume) :=
  ((PiLp.volume_preserving_toLp (Fin 1)).prod (PiLp.volume_preserving_toLp (Fin n))).comp
    ((rotate_volume e β σ).comp (((rearrange_volume e).symm (rearrange e)).comp
      (PiLp.volume_preserving_ofLp (Fin d))))

theorem rearrange_fst (e : Axes 1 n d) (x : Point d) (i : Fin 1) :
    ((rearrange e).symm x).1 i = x (e (.inl i)) := by
  rw [← first e,MeasurableEquiv.apply_symm_apply]

theorem rearrange_snd (e : Axes 1 n d) (x : Point d) (i : Fin n) :
    ((rearrange e).symm x).2 i = x (e (.inr i)) := by
  rw [← last e,MeasurableEquiv.apply_symm_apply]

theorem dual_fst (e : Axes 1 n d) (hσ : |σ| = 1) (x : Euclidean d) :
    (dual e β σ x).1.ofLp 0 = -∑ i, x.ofLp i * center β σ i := by
  change reflect (-center β σ (e (.inl 0))) ((rearrange e).symm x.ofLp).1 0 -
    sumTail e (center β σ) ((rearrange e).symm x.ofLp).2 0 = _
  rw [reflect_at (by rw [abs_neg,center_abs β hσ]),rearrange_fst,
    ← Equiv.sum_comp e,Fintype.sum_sum_type,Fin.sum_univ_one]
  simp only [sumTail,tail,rearrange_snd]
  ring

theorem dual_snd (e : Axes 1 n d) (β : Point d) (σ : ℝ) (x : Euclidean d) (i : Fin n) :
    (dual e β σ x).2.ofLp i =
      x.ofLp (e (.inr i)) - -σ * (dual e β σ x).1.ofLp 0 * tail e β i := by
  rw [← rearrange_snd e x.ofLp i]
  rfl

end AHT.Examples.SingleIndex
