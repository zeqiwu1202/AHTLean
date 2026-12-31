import AHT.Examples.Shear

/-! An explicit parametrization of the index level sets, and its dual
pairing with the volume-preserving substitution. -/

open MeasureTheory AHT.LowerBound Finset
noncomputable section
namespace AHT.Examples.SingleIndex
open Bump Spectrum

variable {n d : ℕ} {β : Point d} {σ : ℝ}

def embed (e : Axes 1 n d) (y : Point n) := rearrange e (0,y)

def plane (e : Axes 1 n d) (β : Point d) (σ : ℝ) (y : Point n) (i : Fin d) :=
  embed e y i - σ * index β (embed e y) * center β σ i

theorem embed_sum (e : Axes 1 n d) (b : Point d) (y : Point n) :
    (∑ i, b i * embed e y i) = ∑ i, tail e b i * y i := by
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp [embed,first,last,tail]

theorem plane_orthogonal (e : Axes 1 n d) (hb : UnitOne β) (hσ : |σ| = 1) (y : Point n) :
    index β (plane e β σ y) = 0 := by
  have h : ∑ i, β i * center β σ i = σ := by
    change index β (fun i => σ * vertex β i) = _
    rw [vertex_eval,show (∑ i, |β i|) = 1 from hb,mul_one]
  have hh : σ ^ 2 = 1 := by rw [← sq_abs,hσ,one_pow]
  unfold index plane
  simp only [index,mul_sub,sum_sub_distrib]
  have he (i : Fin d) :
      β i * (σ * (∑ j, β j * embed e y j) * center β σ i) =
      (σ * (∑ j, β j * embed e y j)) * (β i * center β σ i) := by ring
  simp_rw [he,← mul_sum,h]
  linear_combination -(∑ j, β j * embed e y j) * hh

theorem plane_bound (e : Axes 1 n d) (hb : UnitOne β) (hσ : |σ| = 1) {y : Point n}
    (hy : ∀ i, |y i| ≤ 1/4) (i : Fin d) : |plane e β σ y i| ≤ 1/2 := by
  have h (i : Fin d) : |embed e y i| ≤ 1/4 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => simp [embed,first]
    | inr j => simpa only [embed,last] using hy j
  have ht : |index β (embed e y)| ≤ 1/4 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, |β j| * (1/4) := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
      _ = _ := by rw [← sum_mul,show (∑ j, |β j|) = 1 from hb,one_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,hσ,center_abs β hσ]
  linarith [h i]

theorem pairing (e : Axes 1 n d) (β : Point d) (hσ : |σ| = 1) (x : Euclidean d)
    (s : Euclidean 1) (y : Euclidean n) :
    inner ℝ x ((coordinates d).symm (shift β σ (s.ofLp 0) (plane e β σ y.ofLp))) =
      inner ℝ (dual e β σ x).1 s + inner ℝ (dual e β σ x).2 y := by
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_one,dual_snd]
  change (∑ i, x.ofLp i * (embed e y.ofLp i -
    σ * index β (embed e y.ofLp) * center β σ i - s.ofLp 0 * center β σ i)) = _
  simp only [mul_sub,sum_sub_distrib,sub_mul,dual_fst e hσ,index]
  rw [embed_sum e x.ofLp,embed_sum e β]
  have hh (a : ℝ) : (∑ i, x.ofLp i * (a * center β σ i)) =
      a * ∑ i, x.ofLp i * center β σ i := by simp_rw [mul_left_comm (x.ofLp _)] ; rw [mul_sum]
  rw [hh,hh]
  simp only [tail]
  simp_rw [mul_assoc (-σ * _),← mul_sum]
  ring

theorem wave_pairing (e : Axes 1 n d) (β : Point d) (hσ : |σ| = 1) (x : Euclidean d)
    (s : Euclidean 1) (y : Euclidean n) :
    phase x ((coordinates d).symm (shift β σ (s.ofLp 0) (plane e β σ y.ofLp))) =
      phase (dual e β σ x).1 s * phase (dual e β σ x).2 y := by
  rw [phase,pairing e β hσ,wave_add]
  rfl

end AHT.Examples.SingleIndex
