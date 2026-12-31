import AHT.Examples.PlaneAverage
import AHT.Examples.Increment

/-! A common one-dimensional Sobolev ball for all endpoints and scales,
and a Hölder bound derived from the same increment estimate. -/

open MeasureTheory AHT.LowerBound Real
noncomputable section
namespace AHT.Examples.SingleIndex
open Bump Spectrum FourierSpace Dyadic

variable {n d : ℕ} {β : Point d} {σ p γ R δ C : ℝ}
    {hp : (d:ℝ) < 2*p} {y : Coeff d} {f : ℝ → ℝ}

def Represents (hp : (d:ℝ) < 2*p) (y : Coeff d) (β : Point d) (f : ℝ → ℝ) :=
  ∀ x : Point d, (∀ i, |x i| ≤ 1) → value hp y x = f (index β x)

def IncrementBound (hp : (d:ℝ) < 2*p) (R γ C : ℝ) :=
  ∀ y : Coeff d, ‖y‖ ≤ R → ∀ z : Point d, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ u : Coeff d, ‖u‖ ≤ C * δ^γ ∧ ∀ x : Point d, ‖x‖ ≤ 2 →
      value hp u x = value hp y (z + δ • x) - value hp y z

theorem increments (hpos : 0 < d) (hp : (d:ℝ) < 2*p) (hg : γ < p - (d:ℝ)/2)
    (hg' : 0 < γ) (hγ : γ ≤ 1) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ IncrementBound hp R γ C := by
  obtain ⟨C,hC,he⟩ := increment hpos hp hg hg' hγ hR
  refine ⟨C,hC,?_⟩
  intro y hy z δ hd h1
  obtain ⟨u,hu,h⟩ := he y hy ((coordinates d).symm z) δ hd h1
  exact ⟨u,hu,fun x hx => h ((coordinates d).symm x) hx⟩

theorem center_index (hb : UnitOne β) (s : ℝ) :
    index β (center β s) = s := by
  have h := vertex_eval β s
  rw [show ∑ i, |β i| = 1 from hb,mul_one] at h
  exact h

theorem center_bound (β : Point d) {s : ℝ} (hs : |s| ≤ 1) (i : Fin d) :
    |center β s i| ≤ 1 := by
  simp only [center,abs_mul,vertex]
  split <;> simpa

theorem center_link (hb : UnitOne β) (hf : Represents hp y β f) {s : ℝ}
    (hs : |s| ≤ 1) : value hp y (center β s) = f s := by
  rw [hf _ (center_bound β hs),center_index hb]

theorem link_bound (hy : ‖y‖ ≤ R) (hb : UnitOne β) (hf : Represents hp y β f) {s : ℝ}
    (hs : |s| ≤ 1) : |f s| ≤ constant hp * R := by
  rw [← center_link hb hf hs]
  exact (embedding hp y _).trans (mul_le_mul_of_nonneg_left hy (constant_nonneg hp))

theorem link_regular (hc : 0 ≤ C) (hg : 0 < γ)
    (hi : IncrementBound hp R γ C) (hy : ‖y‖ ≤ R)
    (hb : UnitOne β) (hf : Represents hp y β f)
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |f s - f t| ≤ (constant hp * C + 2 * (constant hp * R)) * |s-t|^γ := by
  have hp' := constant_nonneg hp
  have hR := (norm_nonneg _).trans hy
  by_cases he : s = t
  · rw [he,sub_self,abs_zero]
    positivity
  by_cases hst : |s-t| ≤ 1
  · have hd := abs_pos.mpr (sub_ne_zero.mpr he)
    obtain ⟨u,hu,hu'⟩ := hi y hy (center β t) _ hd hst
    let x := center β ((s-t) / |s-t|)
    have hx : ‖x‖ ≤ 2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
      intro i
      rw [norm_eq_abs,center_abs β (by rw [abs_div,abs_abs,div_self hd.ne'])]
      norm_num
    have hh : center β t + |s-t| • x = center β s := by
      funext i
      simp only [x,center,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
      ring
    rw [← center_link hb hf hs,← center_link hb hf ht,← hh,← hu' _ hx]
    apply (embedding hp u _).trans
    apply (mul_le_mul_of_nonneg_left hu hp').trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ha := link_bound hy hb hf hs
  have hb' := link_bound hy hb hf ht
  apply (abs_sub _ _).trans
  exact (show |f s| + |f t| ≤ constant hp * C + 2 * (constant hp * R) by
    linarith [mul_nonneg hp' hc]).trans (le_mul_of_one_le_right (by positivity)
      (one_le_rpow (le_of_not_ge hst) hg.le))

theorem local_link (e : Axes 1 n d) (w : Kernel (1/4)) (hm : ((1:ℕ):ℝ) < 2*p)
    (hi : IncrementBound hp R γ C) (hy : ‖y‖ ≤ R)
    (hb : UnitOne β) (hf : Represents hp y β f) (hσ : |σ| = 1)
    (hd : 0 < δ) (h1 : δ ≤ 1) :
    ∃ z : Coeff 1, ‖z‖ ≤ projectionConstant n d p w * C * δ^γ ∧
      ∀ s : Half, value hm z (line s) = f (σ * (1 - δ*s)) - f σ := by
  obtain ⟨u,hu,hu'⟩ := hi y hy (center β σ) δ hd h1
  obtain ⟨z,hz,he⟩ := project_plane e hb hσ hp hm w u
  refine ⟨z,hz.trans ?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)
  intro s
  rw [he]
  apply on_plane e hb hσ w
  intro a ha haz
  have hc := cube β hσ haz hd.le h1 s
  have hx : ‖shift β σ s a‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    rw [norm_eq_abs]
    linarith [(hc i).1]
  rw [hu' _ hx,center_link hb hf hσ.le]
  change value hp y (loc β σ δ (shift β σ s a)) - f σ = _
  rw [hf _ (fun i => (hc i).2),loc_index hb ha]

end AHT.Examples.SingleIndex
